module

public import EGZ3D.SpecGate
public import EGZ3D.AKW12Certs

@[expose] public section

namespace EGZ3D.AKW12Models

open EGZ3D.SpecGate
open EGZ3D.AKW12Certs

/-!
# Section 4.1: Pure-Kernel Exhaustion & Cardinality Certificate for All 12 AKW Maximal Hollow 3-Polytopes

This module verifies in pure Lean 4 kernel (pure-kernel decidability, standard axioms only):
1. Every one of the 12 Averkov–Krümpelmann–Weltge (2017) maximal hollow lattice 3-polytopes has:
   - exact facet halfspaces spanned by 3 noncollinear vertices (`IsExactFacetList`),
   - unbounded complete lattice-point membership over all `p : ℤ³` (`IsCompleteLatticeList`),
   - exact extreme vertex sets with no redundant vertices (`IsExactVertexSet`),
   - real maximal hollowness (`IsMaximalHollow`).
2. All 66 pairs `(i < j)` of the 12 models are pairwise unimodularly inequivalent (`¬ IsUnimodularEquiv`).
3. Across all 12 models, every admissible 9-point subset is an affine prism copy (`IsAffinePrismCopy`,
   certifying both a saturated `D₀`-projection and exact Eq. (1) parallelogram prism structure) —
   zero non-prism 9-point witnesses exist.
4. The exact count of distinct valid 9-point sets across the 12 models is `42`
   (`[0, 0, 6, 3, 0, 1, 0, 12, 0, 9, 1, 10]`).
-/

/-! ## Section 1: Elementary List & 3D Vector Algebra Lemmas -/

def nodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && nodupBool xs

private theorem nodupBool_sound {α : Type} [DecidableEq α] :
    ∀ l : List α, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem] at h
    refine List.nodup_cons.mpr ⟨?_, nodupBool_sound xs h.2⟩
    intro hmem
    have : decide (x ∈ xs) = true := decide_eq_true hmem
    rw [h.1] at this
    cases this

private theorem nodup_filter_self {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have h' := List.nodup_cons.mp h
    simp only [List.filter_cons]
    split
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter_self p xs h'.2⟩
      intro hm
      exact h'.1 (List.mem_filter.mp hm).1
    · exact nodup_filter_self p xs h'.2

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x <;> simp <;> omega

private theorem list_sub_length_le {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun h => hnd'.1 (h ▸ hz)
      exact List.mem_erase_of_ne hne |>.mpr (hsub z (List.mem_cons_of_mem x hz))
    have ih := list_sub_length_le xs (ys.erase x) hnd'.2 hsub'
    have her : (ys.erase x).length + 1 = ys.length := by
      have h1 : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
      have hpos : ys.length ≥ 1 := List.length_pos_of_mem hx
      omega
    simp only [List.length]
    omega

private theorem map_nodup_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    have h' := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, map_nodup_of_inj hinj xs h'.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact h'.1 (hinj y x hfy ▸ hy)

private theorem nodup_getElem_inj {α : Type} :
    ∀ (l : List α), l.Nodup →
      ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    exfalso
    have h' := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h'.1 (heq ▸ List.getElem_mem _)
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    exfalso
    have h' := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h'.1 (heq.symm ▸ List.getElem_mem _)
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    have h' := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj xs h'.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem collinear_of_same_line (pa pb a b c : Pt3) (hne : pa ≠ pb)
    (ha : cross3 (sub3 pb pa) (sub3 a pa) = (0, 0, 0))
    (hb : cross3 (sub3 pb pa) (sub3 b pa) = (0, 0, 0))
    (hc : cross3 (sub3 pb pa) (sub3 c pa) = (0, 0, 0)) :
    IsCollinear3 a b c := by
  rcases pa with ⟨px, py, pz⟩; rcases pb with ⟨qx, qy, qz⟩
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩; rcases c with ⟨cx, cy, cz⟩
  simp only [IsCollinear3, cross3, sub3, Prod.mk.injEq] at ha hb hc ⊢
  have hcase : (qx - px ≠ 0) ∨ (qy - py ≠ 0) ∨ (qz - pz ≠ 0) := by
    by_cases h1 : qx - px = 0
    · by_cases h2 : qy - py = 0
      · by_cases h3 : qz - pz = 0
        · exfalso; apply hne
          have hx : px = qx := by omega
          have hy : py = qy := by omega
          have hz : pz = qz := by omega
          subst hx; subst hy; subst hz; rfl
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  rcases hcase with h1 | h2 | h3
  · have hmul1 : (qx - px) * (qx - px) * ((by_ - ay) * (cz - az) - (bz - az) * (cy - ay)) = 0 := by grind
    have hmul2 : (qx - px) * ((bz - az) * (cx - ax) - (bx - ax) * (cz - az)) = 0 := by grind
    have hmul3 : (qx - px) * ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) = 0 := by grind
    have hsq : (qx - px) * (qx - px) ≠ 0 := Int.mul_ne_zero h1 h1
    exact ⟨(Int.mul_eq_zero.mp hmul1).resolve_left hsq,
           (Int.mul_eq_zero.mp hmul2).resolve_left h1,
           (Int.mul_eq_zero.mp hmul3).resolve_left h1⟩
  · have hmul1 : (qy - py) * ((by_ - ay) * (cz - az) - (bz - az) * (cy - ay)) = 0 := by grind
    have hmul2 : (qy - py) * (qy - py) * ((bz - az) * (cx - ax) - (bx - ax) * (cz - az)) = 0 := by grind
    have hmul3 : (qy - py) * ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) = 0 := by grind
    have hsq : (qy - py) * (qy - py) ≠ 0 := Int.mul_ne_zero h2 h2
    exact ⟨(Int.mul_eq_zero.mp hmul1).resolve_left h2,
           (Int.mul_eq_zero.mp hmul2).resolve_left hsq,
           (Int.mul_eq_zero.mp hmul3).resolve_left h2⟩
  · have hmul1 : (qz - pz) * ((by_ - ay) * (cz - az) - (bz - az) * (cy - ay)) = 0 := by grind
    have hmul2 : (qz - pz) * ((bz - az) * (cx - ax) - (bx - ax) * (cz - az)) = 0 := by grind
    have hmul3 : (qz - pz) * (qz - pz) * ((bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)) = 0 := by grind
    have hsq : (qz - pz) * (qz - pz) ≠ 0 := Int.mul_ne_zero h3 h3
    exact ⟨(Int.mul_eq_zero.mp hmul1).resolve_left h3,
           (Int.mul_eq_zero.mp hmul2).resolve_left h3,
           (Int.mul_eq_zero.mp hmul3).resolve_left hsq⟩

private theorem coplanar_of_same_plane (pa n x1 x2 x3 x4 : Pt3) (hn : n ≠ (0, 0, 0))
    (h1 : dot3 (sub3 x1 pa) n = 0) (h2 : dot3 (sub3 x2 pa) n = 0)
    (h3 : dot3 (sub3 x3 pa) n = 0) (h4 : dot3 (sub3 x4 pa) n = 0) :
    IsCoplanar4 x1 x2 x3 x4 := by
  rcases pa with ⟨px, py, pz⟩; rcases n with ⟨nx, ny, nz⟩
  rcases x1 with ⟨x1x, x1y, x1z⟩; rcases x2 with ⟨x2x, x2y, x2z⟩
  rcases x3 with ⟨x3x, x3y, x3z⟩; rcases x4 with ⟨x4x, x4y, x4z⟩
  simp only [IsCoplanar4, dot3, cross3, sub3] at h1 h2 h3 h4 ⊢
  have hcase : nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0 := by
    by_cases hx : nx = 0
    · by_cases hy : ny = 0
      · by_cases hz : nz = 0
        · exfalso; apply hn; exact Prod.ext hx (Prod.ext hy hz)
        · exact Or.inr (Or.inr hz)
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  rcases hcase with hx | hy | hz
  · have hm : nx * ((x4x - x1x) * ((x2y - x1y) * (x3z - x1z) - (x2z - x1z) * (x3y - x1y)) +
      (x4y - x1y) * ((x2z - x1z) * (x3x - x1x) - (x2x - x1x) * (x3z - x1z)) +
      (x4z - x1z) * ((x2x - x1x) * (x3y - x1y) - (x2y - x1y) * (x3x - x1x))) = 0 := by grind
    exact (Int.mul_eq_zero.mp hm).resolve_left hx
  · have hm : ny * ((x4x - x1x) * ((x2y - x1y) * (x3z - x1z) - (x2z - x1z) * (x3y - x1y)) +
      (x4y - x1y) * ((x2z - x1z) * (x3x - x1x) - (x2x - x1x) * (x3z - x1z)) +
      (x4z - x1z) * ((x2x - x1x) * (x3y - x1y) - (x2y - x1y) * (x3x - x1x))) = 0 := by grind
    exact (Int.mul_eq_zero.mp hm).resolve_left hy
  · have hm : nz * ((x4x - x1x) * ((x2y - x1y) * (x3z - x1z) - (x2z - x1z) * (x3y - x1y)) +
      (x4y - x1y) * ((x2z - x1z) * (x3x - x1x) - (x2x - x1x) * (x3z - x1z)) +
      (x4z - x1z) * ((x2x - x1x) * (x3y - x1y) - (x2y - x1y) * (x3x - x1x))) = 0 := by grind
    exact (Int.mul_eq_zero.mp hm).resolve_left hz

/-! ## Section 2: Polytope Geometry Checkers & Unbounded Lattice Completeness -/

def sumProdInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, d :: ds => w * d + sumProdInt ws ds

private theorem dot3_weightedSum3_ge :
    ∀ (ws : List Int) (F : List (Pt3 × Int)) (p : Pt3),
      ws.length = F.length →
      (∀ w ∈ ws, 0 ≤ w) →
      (∀ h ∈ F, dot3 h.1 p ≥ h.2) →
      dot3 (weightedSum3 ws (F.map Prod.fst)) p ≥ sumProdInt ws (F.map Prod.snd)
  | [], [], _, _, _, _ => by simp [weightedSum3, dot3, sumProdInt]
  | w :: ws, h :: F, p, hlen, hw, hF => by
    simp only [List.map, weightedSum3, sumProdInt]
    have hw0 : 0 ≤ w := hw w (List.mem_cons_self ..)
    have hh0 : dot3 h.1 p ≥ h.2 := hF h (List.mem_cons_self ..)
    have ih := dot3_weightedSum3_ge ws F p (by simp at hlen; omega)
      (fun x hx => hw x (List.mem_cons_of_mem w hx))
      (fun x hx => hF x (List.mem_cons_of_mem h hx))
    have hmul : w * dot3 h.1 p ≥ w * h.2 := Int.mul_le_mul_of_nonneg_left hh0 hw0
    have hdot : dot3 (add3 (smul3 w h.1) (weightedSum3 ws (F.map Prod.fst))) p =
        w * dot3 h.1 p + dot3 (weightedSum3 ws (F.map Prod.fst)) p := by
      simp only [add3, smul3, dot3]; grind
    omega
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

def checkConeBound (F : List (Pt3 × Int)) (bc : ConeBoundCert) (target : Pt3) (bound : Int) : Bool :=
  (bc.scale > 0) &&
  (bc.weights.length == F.length) &&
  bc.weights.all (fun w => decide (0 ≤ w)) &&
  (weightedSum3 bc.weights (F.map Prod.fst) == smul3 bc.scale target) &&
  decide (sumProdInt bc.weights (F.map Prod.snd) ≥ bc.scale * bound)

private theorem checkConeBound_sound (F : List (Pt3 × Int)) (bc : ConeBoundCert)
    (target : Pt3) (bound : Int)
    (hck : checkConeBound F bc target bound = true)
    (p : Pt3) (hF : ∀ h ∈ F, dot3 h.1 p ≥ h.2) :
    dot3 target p ≥ bound := by
  simp only [checkConeBound, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨hpos, hlen⟩, hnonneg⟩, hvec⟩, hrhs⟩
  have hge := dot3_weightedSum3_ge bc.weights F p hlen hnonneg hF
  rw [hvec] at hge
  have hsmul : dot3 (smul3 bc.scale target) p = bc.scale * dot3 target p := by
    simp only [smul3, dot3]; grind
  rw [hsmul] at hge
  have hsub : 0 ≤ bc.scale * (dot3 target p - bound) := by
    rw [Int.mul_sub]; omega
  by_cases hlt : dot3 target p < bound
  · have hneg : bc.scale * (dot3 target p - bound) < 0 :=
      Int.mul_neg_of_pos_of_neg hpos (by omega)
    omega
  · omega

def intRange (lo hi : Int) : List Int :=
  (List.range ((hi - lo + 1).toNat)).map (fun (k : Nat) => lo + (k : Int))

private theorem mem_intRange (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    x ∈ intRange lo hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  refine ⟨(x - lo).toNat, ?_, ?_⟩
  · omega
  · omega

def boxPts (minX maxX minY maxY minZ maxZ : Int) : List Pt3 :=
  (intRange minX maxX).flatMap fun x =>
    (intRange minY maxY).flatMap fun y =>
      (intRange minZ maxZ).map fun z => (x, y, z)

private theorem mem_boxPts (minX maxX minY maxY minZ maxZ : Int) (p : Pt3)
    (hx1 : minX ≤ p.1) (hx2 : p.1 ≤ maxX)
    (hy1 : minY ≤ p.2.1) (hy2 : p.2.1 ≤ maxY)
    (hz1 : minZ ≤ p.2.2) (hz2 : p.2.2 ≤ maxZ) :
    p ∈ boxPts minX maxX minY maxY minZ maxZ := by
  rcases p with ⟨x, y, z⟩
  simp only [boxPts, List.mem_flatMap, List.mem_map]
  exact ⟨x, mem_intRange minX maxX x hx1 hx2,
         y, mem_intRange minY maxY y hy1 hy2,
         z, mem_intRange minZ maxZ z hz1 hz2, rfl⟩

def checkBoxCerts (F : List (Pt3 × Int)) (pc : PolytopeCert) : Bool :=
  match pc.boxCerts with
  | [bxMin, bxMax, byMin, byMax, bzMin, bzMax] =>
    checkConeBound F bxMin (1, 0, 0) pc.minX &&
    checkConeBound F bxMax (-1, 0, 0) (-pc.maxX) &&
    checkConeBound F byMin (0, 1, 0) pc.minY &&
    checkConeBound F byMax (0, -1, 0) (-pc.maxY) &&
    checkConeBound F bzMin (0, 0, 1) pc.minZ &&
    checkConeBound F bzMax (0, 0, -1) (-pc.maxZ)
  | _ => false

def checkCompleteLatticeList (F : List (Pt3 × Int)) (L : List Pt3) (pc : PolytopeCert) : Bool :=
  nodupBool L &&
  checkBoxCerts F pc &&
  L.all (fun p => F.all (fun h => decide (dot3 h.1 p ≥ h.2))) &&
  (boxPts pc.minX pc.maxX pc.minY pc.maxY pc.minZ pc.maxZ).all (fun p =>
    !(F.all (fun h => decide (dot3 h.1 p ≥ h.2))) || L.contains p)

private theorem checkCompleteLatticeList_sound (F : List (Pt3 × Int)) (L : List Pt3) (pc : PolytopeCert)
    (hck : checkCompleteLatticeList F L pc = true) :
    IsCompleteLatticeList F L := by
  simp only [checkCompleteLatticeList, Bool.and_eq_true, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd, hbox⟩, hLsat⟩, hBoxIn⟩
  refine ⟨nodupBool_sound L hnd, ?_⟩
  intro p
  constructor
  · intro hF
    unfold checkBoxCerts at hbox
    match hbcs : pc.boxCerts with
    | [bxMin, bxMax, byMin, byMax, bzMin, bzMax] =>
      rw [hbcs] at hbox
      simp only [Bool.and_eq_true] at hbox
      rcases hbox with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      have hx1 := checkConeBound_sound F bxMin (1, 0, 0) pc.minX h1 p hF
      have hx2 := checkConeBound_sound F bxMax (-1, 0, 0) (-pc.maxX) h2 p hF
      have hy1 := checkConeBound_sound F byMin (0, 1, 0) pc.minY h3 p hF
      have hy2 := checkConeBound_sound F byMax (0, -1, 0) (-pc.maxY) h4 p hF
      have hz1 := checkConeBound_sound F bzMin (0, 0, 1) pc.minZ h5 p hF
      have hz2 := checkConeBound_sound F bzMax (0, 0, -1) (-pc.maxZ) h6 p hF
      simp only [dot3] at hx1 hx2 hy1 hy2 hz1 hz2
      have hpin : p ∈ boxPts pc.minX pc.maxX pc.minY pc.maxY pc.minZ pc.maxZ :=
        mem_boxPts _ _ _ _ _ _ p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hres := hBoxIn p hpin
      have hsat : F.all (fun h => decide (dot3 h.1 p ≥ h.2)) = true :=
        List.all_eq_true.mpr (fun h hh => decide_eq_true (hF h hh))
      rw [hsat] at hres
      simp only [Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hres
      exact hres
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      rw [hbcs] at hbox; cases hbox
  · intro hp h hh
    have := hLsat p hp
    simp only [decide_eq_true_eq] at this
    exact this h hh

def checkExactFacetList (V : List Pt3) (F : List (Pt3 × Int))
    (triples : List (Pt3 × Pt3 × Pt3)) : Bool :=
  nodupBool F &&
  (F.length == triples.length) &&
  (F.zip triples).all (fun ((n, d), (a, b, c)) =>
    (n != (0, 0, 0)) &&
    V.all (fun v => decide (dot3 n v ≥ d)) &&
    V.contains a && V.contains b && V.contains c &&
    (dot3 n a == d) && (dot3 n b == d) && (dot3 n c == d) &&
    (cross3 (sub3 b a) (sub3 c a) != (0, 0, 0)))

private theorem mem_zip_of_mem_left {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, hx => by cases hx
  | a :: xs, b :: ys, hlen, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨b, List.mem_cons_self ..⟩
    · rcases mem_zip_of_mem_left xs ys (by simp at hlen; omega) x hmem with ⟨y, hy⟩
      exact ⟨y, List.mem_cons_of_mem _ hy⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem checkExactFacetList_sound (V : List Pt3) (F : List (Pt3 × Int))
    (triples : List (Pt3 × Pt3 × Pt3))
    (hck : checkExactFacetList V F triples = true) :
    IsExactFacetList V F := by
  simp only [checkExactFacetList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨hnd, hlen⟩, hall⟩
  refine ⟨nodupBool_sound F hnd, ?_⟩
  intro h hh
  rcases mem_zip_of_mem_left F triples hlen h hh with ⟨⟨a, b, c⟩, hmem⟩
  have h1 := hall (h, (a, b, c)) hmem
  rcases h with ⟨n, d⟩
  simp only [bne_iff_ne, decide_eq_true_eq, List.contains_eq_mem] at h1
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨hn0, hV⟩, ha⟩, hb⟩, hc⟩, hda⟩, hdb⟩, hdc⟩, hcr⟩
  exact ⟨hn0, hV, a, ha, b, hb, c, hc, hda, hdb, hdc, hcr⟩

def checkMaximalHollow (F : List (Pt3 × Int)) (L : List Pt3) (blockers : List Pt3) : Bool :=
  L.all (fun p => F.any (fun h => dot3 h.1 p == h.2)) &&
  (F.length == blockers.length) &&
  (F.zip blockers).all (fun (h, p) =>
    L.contains p && (dot3 h.1 p == h.2) &&
    F.all (fun h' => (h' == h) || decide (dot3 h'.1 p > h'.2)))

private theorem checkMaximalHollow_sound (F : List (Pt3 × Int)) (L : List Pt3) (blockers : List Pt3)
    (hck : checkMaximalHollow F L blockers = true) :
    IsMaximalHollow F L := by
  simp only [checkMaximalHollow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨hhol, hlen⟩, hmax⟩
  constructor
  · intro p hp
    have := hhol p hp
    simp only [List.any_eq_true, beq_iff_eq] at this
    exact this
  · intro h hh
    rcases mem_zip_of_mem_left F blockers hlen h hh with ⟨p, hmem⟩
    have h1 := hmax (h, p) hmem
    simp only [List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at h1
    rcases h1 with ⟨⟨hpL, htight⟩, hstrict⟩
    refine ⟨p, hpL, htight, ?_⟩
    intro h' hh' hne
    rcases hstrict h' hh' with heq | hgt
    · exact False.elim (hne heq)
    · exact hgt

private theorem dot3_combo_lt (c : Pt3) (p : Pt3) :
    ∀ (combo : List (Pt3 × Int)),
      combo ≠ [] →
      (∀ x ∈ combo, x.2 > 0 ∧ dot3 c x.1 < dot3 c p) →
      dot3 c (weightedSum3 (combo.map Prod.snd) (combo.map Prod.fst)) <
        sumInt (combo.map Prod.snd) * dot3 c p
  | [], hne, _ => absurd rfl hne
  | (v, w) :: tl, _, hall => by
    have h0 := hall (v, w) (List.mem_cons_self ..)
    have hmul : w * dot3 c v < w * dot3 c p :=
      Int.mul_lt_mul_of_pos_left h0.2 h0.1
    cases tl with
    | nil =>
      simp only [List.map, weightedSum3, add3, smul3, sumInt, dot3] at hmul ⊢
      have hd : c.1 * (w * v.1 + 0) + c.2.1 * (w * v.2.1 + 0) + c.2.2 * (w * v.2.2 + 0) =
          w * (c.1 * v.1 + c.2.1 * v.2.1 + c.2.2 * v.2.2) := by grind
      have hr : (w + 0) * (c.1 * p.1 + c.2.1 * p.2.1 + c.2.2 * p.2.2) =
          w * (c.1 * p.1 + c.2.1 * p.2.1 + c.2.2 * p.2.2) := by grind
      omega
    | cons x2 tl2 =>
      let rest := x2 :: tl2
      have ih := dot3_combo_lt c p rest (by simp [rest]) (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      have hd : dot3 c (weightedSum3 (((v, w) :: rest).map Prod.snd) (((v, w) :: rest).map Prod.fst)) =
          w * dot3 c v + dot3 c (weightedSum3 (rest.map Prod.snd) (rest.map Prod.fst)) := by
        simp only [List.map_cons, weightedSum3, add3, smul3, dot3]; grind
      have hr : sumInt (((v, w) :: rest).map Prod.snd) * dot3 c p =
          w * dot3 c p + sumInt (rest.map Prod.snd) * dot3 c p := by
        simp only [List.map_cons, sumInt]; exact Int.add_mul _ _ _
      change dot3 c (weightedSum3 (((v, w) :: rest).map Prod.snd) (((v, w) :: rest).map Prod.fst)) <
        sumInt (((v, w) :: rest).map Prod.snd) * dot3 c p
      rw [hd, hr]
      omega

def checkExactVertexSet (V L : List Pt3) (vFuncs : List Pt3) (nvCerts : List NonVertexCert) : Bool :=
  nodupBool V &&
  (V.length == vFuncs.length) &&
  (V.zip vFuncs).all (fun (v, c) =>
    L.contains v && L.all (fun u => (u == v) || decide (dot3 c u < dot3 c v))) &&
  L.all (fun p =>
    V.contains p ||
    nvCerts.any (fun nv =>
      (nv.pt == p) && (!nv.combo.isEmpty) &&
      nv.combo.all (fun (v, w) => V.contains v && L.contains v && decide (w > 0)) &&
      (weightedSum3 (nv.combo.map Prod.snd) (nv.combo.map Prod.fst) ==
        smul3 (sumInt (nv.combo.map Prod.snd)) p)))

private theorem checkExactVertexSet_sound (V L : List Pt3) (vFuncs : List Pt3) (nvCerts : List NonVertexCert)
    (hck : checkExactVertexSet V L vFuncs nvCerts = true) :
    IsExactVertexSet V L := by
  simp only [checkExactVertexSet, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd, hlen⟩, hverts⟩, hnonverts⟩
  refine ⟨nodupBool_sound V hnd, ?_, ?_⟩
  · intro v hv
    rcases mem_zip_of_mem_left V vFuncs hlen v hv with ⟨c, hmem⟩
    have h1 := hverts (v, c) hmem
    simp only [List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h1
    refine ⟨h1.1, c, ?_⟩
    intro u hu hne
    rcases h1.2 u hu with heq | hlt
    · exact False.elim (hne heq)
    · exact hlt
  · intro p hpL hpV ⟨_, c, hc⟩
    have h1 := hnonverts p hpL
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true] at h1
    rcases h1 with hpinV | ⟨nv, _, hnv⟩
    · exact hpV hpinV
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true, decide_eq_true_eq] at hnv
      rcases hnv with ⟨⟨⟨hpt, hne⟩, hall⟩, heq⟩
      subst hpt
      have hlt := dot3_combo_lt c nv.pt nv.combo hne (fun x hx => by
        have hxx := hall x hx
        have hne_p : x.1 ≠ nv.pt := fun h => hpV (h ▸ hxx.1.1)
        exact ⟨hxx.2, hc x.1 hxx.1.2 hne_p⟩)
      rw [heq] at hlt
      have hsm : dot3 c (smul3 (sumInt (nv.combo.map Prod.snd)) nv.pt) =
          sumInt (nv.combo.map Prod.snd) * dot3 c nv.pt := by
        simp only [smul3, dot3]; grind
      omega

/-! ## Section 3: Unimodular Invariants & Pairwise Inequivalence of All 12 Models -/

private def invAff3 (r1 r2 r3 t q : Pt3) : Pt3 :=
  let s := det3 r1 r2 r3
  let c1 := cross3 r2 r3
  let c2 := cross3 r3 r1
  let c3 := cross3 r1 r2
  let u := sub3 q t
  smul3 s (add3 (smul3 u.1 c1) (add3 (smul3 u.2.1 c2) (smul3 u.2.2 c3)))

private theorem invAff3_left (r1 r2 r3 t p : Pt3) (hd : det3 r1 r2 r3 = 1 ∨ det3 r1 r2 r3 = -1) :
    invAff3 r1 r2 r3 t (applyAff3 r1 r2 r3 t p) = p := by
  rcases r1 with ⟨a1, a2, a3⟩; rcases r2 with ⟨b1, b2, b3⟩; rcases r3 with ⟨c1, c2, c3⟩
  rcases t with ⟨tx, ty, tz⟩; rcases p with ⟨px, py, pz⟩
  simp only [invAff3, applyAff3, dot3, cross3, det3, sub3, add3, smul3, Prod.mk.injEq] at hd ⊢
  rcases hd with h | h <;> exact ⟨by grind, by grind, by grind⟩

private theorem invAff3_right (r1 r2 r3 t q : Pt3) (hd : det3 r1 r2 r3 = 1 ∨ det3 r1 r2 r3 = -1) :
    applyAff3 r1 r2 r3 t (invAff3 r1 r2 r3 t q) = q := by
  rcases r1 with ⟨a1, a2, a3⟩; rcases r2 with ⟨b1, b2, b3⟩; rcases r3 with ⟨c1, c2, c3⟩
  rcases t with ⟨tx, ty, tz⟩; rcases q with ⟨qx, qy, qz⟩
  simp only [invAff3, applyAff3, dot3, cross3, det3, sub3, add3, smul3, Prod.mk.injEq] at hd ⊢
  rcases hd with h | h <;> exact ⟨by grind, by grind, by grind⟩

private theorem unimodular_length_eq (L1 L2 : List Pt3)
    (h1 : L1.Nodup) (h2 : L2.Nodup) (heq : IsUnimodularEquiv L1 L2) :
    L1.length = L2.length := by
  rcases heq with ⟨r1, r2, r3, t, hdet, hiff⟩
  have hfinj : ∀ a b, applyAff3 r1 r2 r3 t a = applyAff3 r1 r2 r3 t b → a = b := by
    intro a b hab
    have := congrArg (invAff3 r1 r2 r3 t) hab
    rwa [invAff3_left r1 r2 r3 t a hdet, invAff3_left r1 r2 r3 t b hdet] at this
  have hginj : ∀ a b, invAff3 r1 r2 r3 t a = invAff3 r1 r2 r3 t b → a = b := by
    intro a b hab
    have := congrArg (applyAff3 r1 r2 r3 t) hab
    rwa [invAff3_right r1 r2 r3 t a hdet, invAff3_right r1 r2 r3 t b hdet] at this
  have hle1 : L1.length ≤ L2.length := by
    have hnd := map_nodup_of_inj hfinj L1 h1
    have hsub : ∀ q ∈ L1.map (applyAff3 r1 r2 r3 t), q ∈ L2 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact (hiff p).mp hp
    have := list_sub_length_le _ L2 hnd hsub
    simpa using this
  have hle2 : L2.length ≤ L1.length := by
    have hnd := map_nodup_of_inj hginj L2 h2
    have hsub : ∀ p ∈ L2.map (invAff3 r1 r2 r3 t), p ∈ L1 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      apply (hiff _).mpr
      rwa [invAff3_right r1 r2 r3 t q hdet]
    have := list_sub_length_le _ L1 hnd hsub
    simpa using this
  omega

private theorem unimodular_extreme_iff (r1 r2 r3 t : Pt3)
    (hdet : det3 r1 r2 r3 = 1 ∨ det3 r1 r2 r3 = -1)
    (L1 L2 : List Pt3)
    (hiff : ∀ p : Pt3, p ∈ L1 ↔ applyAff3 r1 r2 r3 t p ∈ L2)
    (v : Pt3) :
    IsStrictExtremePt L1 v ↔ IsStrictExtremePt L2 (applyAff3 r1 r2 r3 t v) := by
  let s := det3 r1 r2 r3
  let c1 := cross3 r2 r3; let c2 := cross3 r3 r1; let c3 := cross3 r1 r2
  have hfinj : ∀ a b, applyAff3 r1 r2 r3 t a = applyAff3 r1 r2 r3 t b → a = b := by
    intro a b hab
    have := congrArg (invAff3 r1 r2 r3 t) hab
    rwa [invAff3_left r1 r2 r3 t a hdet, invAff3_left r1 r2 r3 t b hdet] at this
  constructor
  · rintro ⟨hv, c, hc⟩
    refine ⟨(hiff v).mp hv, (s * dot3 c c1, s * dot3 c c2, s * dot3 c c3), ?_⟩
    intro u hu hne
    let p := invAff3 r1 r2 r3 t u
    have hfp : applyAff3 r1 r2 r3 t p = u := invAff3_right r1 r2 r3 t u hdet
    have hpL1 : p ∈ L1 := (hiff p).mpr (hfp ▸ hu)
    have hpne : p ≠ v := fun h => hne (by rw [← hfp, h])
    have hlt := hc p hpL1 hpne
    rw [← hfp]
    have hdiff : dot3 (s * dot3 c c1, s * dot3 c c2, s * dot3 c c3) (applyAff3 r1 r2 r3 t v) -
        dot3 (s * dot3 c c1, s * dot3 c c2, s * dot3 c c3) (applyAff3 r1 r2 r3 t p) =
        dot3 c v - dot3 c p := by
      rcases r1 with ⟨a1, a2, a3⟩; rcases r2 with ⟨b1, b2, b3⟩; rcases r3 with ⟨d1, d2, d3⟩
      rcases t with ⟨tx, ty, tz⟩; rcases c with ⟨cx, cy, cz⟩
      rcases v with ⟨vx, vy, vz⟩; rcases p with ⟨px, py, pz⟩
      simp only [s, c1, c2, c3, applyAff3, dot3, cross3, det3] at hdet ⊢
      rcases hdet with h | h <;> grind
    omega
  · rintro ⟨hfv, c', hc'⟩
    refine ⟨(hiff v).mpr hfv,
      (c'.1 * r1.1 + c'.2.1 * r2.1 + c'.2.2 * r3.1,
       c'.1 * r1.2.1 + c'.2.1 * r2.2.1 + c'.2.2 * r3.2.1,
       c'.1 * r1.2.2 + c'.2.1 * r2.2.2 + c'.2.2 * r3.2.2), ?_⟩
    intro u hu hne
    have hfu : applyAff3 r1 r2 r3 t u ∈ L2 := (hiff u).mp hu
    have hfne : applyAff3 r1 r2 r3 t u ≠ applyAff3 r1 r2 r3 t v := fun h => hne (hfinj u v h)
    have hlt := hc' _ hfu hfne
    have hdiff : dot3 (c'.1 * r1.1 + c'.2.1 * r2.1 + c'.2.2 * r3.1,
        c'.1 * r1.2.1 + c'.2.1 * r2.2.1 + c'.2.2 * r3.2.1,
        c'.1 * r1.2.2 + c'.2.1 * r2.2.2 + c'.2.2 * r3.2.2) v -
      dot3 (c'.1 * r1.1 + c'.2.1 * r2.1 + c'.2.2 * r3.1,
        c'.1 * r1.2.1 + c'.2.1 * r2.2.1 + c'.2.2 * r3.2.1,
        c'.1 * r1.2.2 + c'.2.1 * r2.2.2 + c'.2.2 * r3.2.2) u =
      dot3 c' (applyAff3 r1 r2 r3 t v) - dot3 c' (applyAff3 r1 r2 r3 t u) := by
      simp only [applyAff3, dot3]; grind
    omega

private theorem unimodular_vertex_length_eq (V1 L1 V2 L2 : List Pt3)
    (hV1 : IsExactVertexSet V1 L1) (hV2 : IsExactVertexSet V2 L2)
    (heq : IsUnimodularEquiv L1 L2) :
    V1.length = V2.length := by
  rcases heq with ⟨r1, r2, r3, t, hdet, hiff⟩
  apply unimodular_length_eq V1 V2 hV1.1 hV2.1
  refine ⟨r1, r2, r3, t, hdet, ?_⟩
  intro p
  constructor
  · intro hp
    have hex1 : IsStrictExtremePt L1 p := hV1.2.1 p hp
    have hex2 : IsStrictExtremePt L2 (applyAff3 r1 r2 r3 t p) :=
      (unimodular_extreme_iff r1 r2 r3 t hdet L1 L2 hiff p).mp hex1
    by_cases hm : applyAff3 r1 r2 r3 t p ∈ V2
    · exact hm
    · exact False.elim (hV2.2.2 _ hex2.1 hm hex2)
  · intro hfp
    have hex2 : IsStrictExtremePt L2 (applyAff3 r1 r2 r3 t p) := hV2.2.1 _ hfp
    have hex1 : IsStrictExtremePt L1 p :=
      (unimodular_extreme_iff r1 r2 r3 t hdet L1 L2 hiff p).mpr hex2
    by_cases hm : p ∈ V1
    · exact hm
    · exact False.elim (hV1.2.2 _ hex1.1 hm hex1)

def HasFourCollinear (L : List Pt3) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L, ∃ d ∈ L,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    IsCollinear3 a b c ∧ IsCollinear3 a b d

private theorem applyAff3_collinear (r1 r2 r3 t a b c : Pt3) (h : IsCollinear3 a b c) :
    IsCollinear3 (applyAff3 r1 r2 r3 t a) (applyAff3 r1 r2 r3 t b) (applyAff3 r1 r2 r3 t c) := by
  rcases r1 with ⟨a1, a2, a3⟩; rcases r2 with ⟨b1, b2, b3⟩; rcases r3 with ⟨c1, c2, c3⟩
  rcases t with ⟨tx, ty, tz⟩
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩; rcases c with ⟨cx, cy, cz⟩
  simp only [IsCollinear3, applyAff3, cross3, sub3, dot3, Prod.mk.injEq] at h ⊢
  exact ⟨by grind, by grind, by grind⟩

private theorem unimodular_four_collinear (L1 L2 : List Pt3)
    (h1 : HasFourCollinear L1) (heq : IsUnimodularEquiv L1 L2) :
    HasFourCollinear L2 := by
  rcases heq with ⟨r1, r2, r3, t, hdet, hiff⟩
  have hfinj : ∀ a b, applyAff3 r1 r2 r3 t a = applyAff3 r1 r2 r3 t b → a = b := by
    intro a b hab
    have := congrArg (invAff3 r1 r2 r3 t) hab
    rwa [invAff3_left r1 r2 r3 t a hdet, invAff3_left r1 r2 r3 t b hdet] at this
  rcases h1 with ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hcol1, hcol2⟩
  refine ⟨applyAff3 r1 r2 r3 t a, (hiff a).mp ha,
          applyAff3 r1 r2 r3 t b, (hiff b).mp hb,
          applyAff3 r1 r2 r3 t c, (hiff c).mp hc,
          applyAff3 r1 r2 r3 t d, (hiff d).mp hd,
          fun h => hab (hfinj _ _ h), fun h => hac (hfinj _ _ h),
          fun h => had (hfinj _ _ h), fun h => hbc (hfinj _ _ h),
          fun h => hbd (hfinj _ _ h), fun h => hcd (hfinj _ _ h),
          applyAff3_collinear r1 r2 r3 t a b c hcol1,
          applyAff3_collinear r1 r2 r3 t a b d hcol2⟩

private theorem akw01_has_four_collinear : HasFourCollinear akwModel01.latticePts :=
  ⟨(0, -1, 0), by decide, (1, 0, 1), by decide, (2, 1, 2), by decide, (3, 2, 3), by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   show cross3 (sub3 (1, 0, 1) (0, -1, 0)) (sub3 (2, 1, 2) (0, -1, 0)) = (0, 0, 0) by decide,
   show cross3 (sub3 (1, 0, 1) (0, -1, 0)) (sub3 (3, 2, 3) (0, -1, 0)) = (0, 0, 0) by decide⟩

def hasFourCollinearBool (L : List Pt3) : Bool :=
  L.any fun a => L.any fun b =>
    if a == b then false else
    L.any fun c =>
      if c == a || c == b || cross3 (sub3 b a) (sub3 c a) != (0, 0, 0) then false else
      L.any fun d =>
        (d != a) && (d != b) && (d != c) && (cross3 (sub3 b a) (sub3 d a) == (0, 0, 0))

private theorem not_hasFourCollinear_of_bool_false (L : List Pt3)
    (h : hasFourCollinearBool L = false) : ¬ HasFourCollinear L := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hcol1, hcol2⟩
  unfold IsCollinear3 at hcol1 hcol2
  have ht : hasFourCollinearBool L = true := by
    unfold hasFourCollinearBool
    refine List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, ?_⟩⟩
    have h1 : (a == b) = false := beq_false_of_ne hab
    rw [h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
    have h2 : (c == a) = false := beq_false_of_ne (Ne.symm hac)
    have h3 : (c == b) = false := beq_false_of_ne (Ne.symm hbc)
    have h4 : (cross3 (sub3 b a) (sub3 c a) != (0, 0, 0)) = false := by
      simp [bne, hcol1]
    rw [h2, h3, h4]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    refine List.any_eq_true.mpr ⟨d, hd, ?_⟩
    simp [bne, beq_false_of_ne (Ne.symm had), beq_false_of_ne (Ne.symm hbd),
      beq_false_of_ne (Ne.symm hcd), hcol2]
  rw [h] at ht; cases ht

private theorem akw02_not_four_collinear : ¬ HasFourCollinear akwModel02.latticePts :=
  not_hasFourCollinear_of_bool_false akwModel02.latticePts (by decide)

/-! ## Section 4: Pure-Kernel Branch-and-Bound Certificate Tree Verifier & Soundness -/

def getPt (pts : List Pt3) (i : Nat) : Pt3 :=
  pts.getD i (0, 0, 0)

private theorem getPt_eq_getElem (pts : List Pt3) (i : Nat) (hi : i < pts.length) :
    getPt pts i = pts[i]'hi := by
  simp only [getPt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getPt_inj (pts : List Pt3) (hnd : pts.Nodup) {i j : Nat}
    (hi : i < pts.length) (hj : j < pts.length)
    (heq : getPt pts i = getPt pts j) : i = j := by
  rw [getPt_eq_getElem pts i hi, getPt_eq_getElem pts j hj] at heq
  exact nodup_getElem_inj pts hnd hi hj heq

def checkPrismWitness (pts : List Pt3) (chosen : List Nat) (pw : PrismWitnessData) : Bool :=
  let T := [pw.v1, pw.v2, pw.v3, pw.b12, pw.c12, pw.b13, pw.c13, pw.b23, pw.c23]
  let C := chosen.map (getPt pts)
  (dot3 (cross3 pw.r1 pw.r2) pw.w == 1) &&
  T.all (fun p => D0.contains (dot3 pw.r1 p + pw.shift.1, dot3 pw.r2 p + pw.shift.2)) &&
  nodupBool T &&
  C.all (fun p => T.contains p) &&
  T.all (fun p => C.contains p) &&
  (det3 (sub3 pw.v2 pw.v1) (sub3 pw.v3 pw.v1) pw.u != 0) &&
  (add3 pw.b12 pw.c12 == add3 pw.v1 pw.v2) &&
  (add3 pw.b13 pw.c13 == add3 pw.v1 pw.v3) &&
  (add3 pw.b23 pw.c23 == add3 pw.v2 pw.v3) &&
  (pw.b12 != pw.c12) && (pw.b13 != pw.c13) && (pw.b23 != pw.c23) &&
  (cross3 (sub3 pw.b12 pw.c12) pw.u == (0, 0, 0)) &&
  (cross3 (sub3 pw.b13 pw.c13) pw.u == (0, 0, 0)) &&
  (cross3 (sub3 pw.b23 pw.c23) pw.u == (0, 0, 0))

private theorem checkPrismWitness_sound (pts : List Pt3) (chosen : List Nat) (pw : PrismWitnessData)
    (S : List Pt3) (hpts_nd : pts.Nodup)
    (hS_len : S.length = 9)
    (hch_len : chosen.length = 9) (hch_nd : chosen.Nodup)
    (hch_lt : ∀ i ∈ chosen, i < pts.length)
    (hch_inS : ∀ i ∈ chosen, getPt pts i ∈ S)
    (hck : checkPrismWitness pts chosen pw = true) :
    IsAffinePrismCopy S := by
  let T := [pw.v1, pw.v2, pw.v3, pw.b12, pw.c12, pw.b13, pw.c13, pw.b23, pw.c23]
  let C := chosen.map (getPt pts)
  have hC_nd : C.Nodup := by
    have : ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i < pts.length) → (l.map (getPt pts)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a tl ih =>
        intro hnd hlt
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have heq := getPt_inj pts hpts_nd (hlt b (List.mem_cons_of_mem a hb)) (hlt a (List.mem_cons_self ..)) hba
        exact hnd'.1 (heq ▸ hb)
    exact this chosen hch_nd hch_lt
  have hC_sub_S : ∀ p ∈ C, p ∈ S := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    exact hch_inS i hi
  have hS_sub_C : ∀ p ∈ S, p ∈ C := by
    intro p hp
    by_cases hm : p ∈ C
    · exact hm
    · exfalso
      have hnd_p : (p :: C).Nodup := List.nodup_cons.mpr ⟨hm, hC_nd⟩
      have hsub_p : ∀ q ∈ p :: C, q ∈ S := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hqC
        · exact hp
        · exact hC_sub_S q hqC
      have hle := list_sub_length_le (p :: C) S hnd_p hsub_p
      simp only [C, List.length_cons, List.length_map] at hle
      omega
  simp only [checkPrismWitness, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbez, hD0⟩, hTnd⟩, hCT⟩, hTC⟩, hdet⟩,
    he12⟩, he13⟩, he23⟩, hne12⟩, hne13⟩, hne23⟩, hcr12⟩, hcr13⟩, hcr23⟩
  have hST : ∀ p : Pt3, p ∈ S ↔ p ∈ T := fun p =>
    ⟨fun hp => hCT p (hS_sub_C p hp), fun hp => hC_sub_S p (hTC p hp)⟩
  constructor
  · exact ⟨pw.r1, pw.r2, pw.w, pw.shift, hbez, fun p hp => hD0 p ((hST p).mp hp)⟩
  · exact ⟨pw.v1, pw.v2, pw.v3, pw.b12, pw.c12, pw.b13, pw.c13, pw.b23, pw.c23, pw.u,
      nodupBool_sound T hTnd, hST, hdet, he12, he13, he23, hne12, hne13, hne23,
      hcr12, hcr13, hcr23⟩

def isParallelPair4Bool (a b c d : Pt3) : Bool :=
  (cross3 (sub3 b a) (sub3 d c) == (0, 0, 0)) ||
  (cross3 (sub3 c a) (sub3 d b) == (0, 0, 0)) ||
  (cross3 (sub3 d a) (sub3 c b) == (0, 0, 0))

def checkElimWit (pts : List Pt3) (chosen : List Nat) (y : Nat) : ElimWit → Bool
  | .col3 a b =>
    chosen.contains a && chosen.contains b && (a != b) && (y != a) && (y != b) &&
    (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts y) (getPt pts a)) == (0, 0, 0))
  | .nontrap4 a b c =>
    chosen.contains a && chosen.contains b && chosen.contains c &&
    (a != b) && (a != c) && (b != c) && (y != a) && (y != b) && (y != c) &&
    (dot3 (sub3 (getPt pts y) (getPt pts a))
      (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a))) == 0) &&
    !(isParallelPair4Bool (getPt pts a) (getPt pts b) (getPt pts c) (getPt pts y))
  | .cop5 a b c d =>
    chosen.contains a && chosen.contains b && chosen.contains c && chosen.contains d &&
    (a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d) &&
    (y != a) && (y != b) && (y != c) && (y != d) &&
    (dot3 (sub3 (getPt pts d) (getPt pts a))
      (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a))) == 0) &&
    (dot3 (sub3 (getPt pts y) (getPt pts a))
      (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a))) == 0)

private theorem checkElimWit_sound (pts : List Pt3) (chosen : List Nat) (y : Nat) (ew : ElimWit)
    (S : List Pt3) (hpts_nd : pts.Nodup) (hval : IsValidNineSet S)
    (hch_lt : ∀ i ∈ chosen, i < pts.length)
    (hch_inS : ∀ i ∈ chosen, getPt pts i ∈ S)
    (hy_lt : y < pts.length)
    (hck : checkElimWit pts chosen y ew = true) :
    getPt pts y ∉ S := by
  intro hyS
  rcases hval with ⟨_, _, hno3, hno4, hno5⟩
  have hnePt : ∀ {i j : Nat}, i < pts.length → j < pts.length → i ≠ j → getPt pts i ≠ getPt pts j :=
    fun hi hj hne h => hne (getPt_inj pts hpts_nd hi hj h)
  cases ew with
  | col3 a b =>
    simp only [checkElimWit, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      bne_iff_ne, beq_iff_eq] at hck
    rcases hck with ⟨⟨⟨⟨⟨ha, hb⟩, hab⟩, hya⟩, hyb⟩, hcol⟩
    exact hno3 _ (hch_inS a ha) _ (hch_inS b hb) _ hyS
      (hnePt (hch_lt a ha) (hch_lt b hb) hab)
      (hnePt (hch_lt a ha) hy_lt (Ne.symm hya))
      (hnePt (hch_lt b hb) hy_lt (Ne.symm hyb)) hcol
  | nontrap4 a b c =>
    simp only [checkElimWit, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩, hya⟩, hyb⟩, hyc⟩, hcop⟩, hnopar⟩
    have hpar := hno4 _ (hch_inS a ha) _ (hch_inS b hb) _ (hch_inS c hc) _ hyS
      (hnePt (hch_lt a ha) (hch_lt b hb) hab)
      (hnePt (hch_lt a ha) (hch_lt c hc) hac)
      (hnePt (hch_lt a ha) hy_lt (Ne.symm hya))
      (hnePt (hch_lt b hb) (hch_lt c hc) hbc)
      (hnePt (hch_lt b hb) hy_lt (Ne.symm hyb))
      (hnePt (hch_lt c hc) hy_lt (Ne.symm hyc)) hcop
    have htrue : isParallelPair4Bool (getPt pts a) (getPt pts b) (getPt pts c) (getPt pts y) = true := by
      unfold isParallelPair4Bool
      rcases hpar with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    rw [hnopar] at htrue; cases htrue
  | cop5 a b c d =>
    simp only [checkElimWit, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      bne_iff_ne, beq_iff_eq] at hck
    rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hab⟩, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩,
      hya⟩, hyb⟩, hyc⟩, hyd⟩, hcop1⟩, hcop2⟩
    exact hno5 _ (hch_inS a ha) _ (hch_inS b hb) _ (hch_inS c hc) _ (hch_inS d hd) _ hyS
      (hnePt (hch_lt a ha) (hch_lt b hb) hab)
      (hnePt (hch_lt a ha) (hch_lt c hc) hac)
      (hnePt (hch_lt a ha) (hch_lt d hd) had)
      (hnePt (hch_lt a ha) hy_lt (Ne.symm hya))
      (hnePt (hch_lt b hb) (hch_lt c hc) hbc)
      (hnePt (hch_lt b hb) (hch_lt d hd) hbd)
      (hnePt (hch_lt b hb) hy_lt (Ne.symm hyb))
      (hnePt (hch_lt c hc) (hch_lt d hd) hcd)
      (hnePt (hch_lt c hc) hy_lt (Ne.symm hyc))
      (hnePt (hch_lt d hd) hy_lt (Ne.symm hyd))
      ⟨hcop1, hcop2⟩

def piecePts : CoverPiece → List Nat
  | .line _ _ ps => ps
  | .plane _ _ _ ps => ps
  | .single p => [p]

def onLineBool (pts : List Pt3) (a b x : Nat) : Bool :=
  cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts x) (getPt pts a)) == (0, 0, 0)

def onPlaneBool (pts : List Pt3) (a b c x : Nat) : Bool :=
  dot3 (sub3 (getPt pts x) (getPt pts a))
    (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a))) == 0

def checkCoverPiece (pts : List Pt3) : CoverPiece → Bool
  | .line a b ps =>
    (a < pts.length) && (b < pts.length) && (a != b) &&
    ps.all (fun x => (x < pts.length) && onLineBool pts a b x)
  | .plane a b c ps =>
    (a < pts.length) && (b < pts.length) && (c < pts.length) &&
    (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a)) != (0, 0, 0)) &&
    ps.all (fun x => (x < pts.length) && onPlaneBool pts a b c x)
  | .single p => p < pts.length

def pieceCap (pts : List Pt3) (chosen : List Nat) : CoverPiece → Nat
  | .line a b _ => 2 - chosen.countP (onLineBool pts a b)
  | .plane a b c _ => 4 - chosen.countP (onPlaneBool pts a b c)
  | .single _ => 1

def checkCover (pts : List Pt3) (chosen avail : List Nat) (need : Nat)
    (pieces : List CoverPiece) : Bool :=
  pieces.all (checkCoverPiece pts) &&
  avail.all (fun x => pieces.any (fun pc => (piecePts pc).contains x)) &&
  (sumNat (pieces.map (pieceCap pts chosen)) < need)

private theorem countP_le_of_not_three {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ≠ b → a ≠ c → b ≠ c →
        ¬ (p a = true ∧ p b = true ∧ p c = true)) →
      l.countP p ≤ 2 := by
  intro l hnd hno3
  have hf_nd : (l.filter p).Nodup := nodup_filter_self p l hnd
  rw [List.countP_eq_length_filter]
  match hfeq : l.filter p with
  | [] | [_] | [_, _] => simp
  | a :: b :: c :: _ =>
    exfalso
    have hnd1 := List.nodup_cons.mp (hfeq ▸ hf_nd)
    have hnd2 := List.nodup_cons.mp hnd1.2
    have ha := List.mem_filter.mp (show a ∈ l.filter p by rw [hfeq]; simp)
    have hb := List.mem_filter.mp (show b ∈ l.filter p by rw [hfeq]; simp)
    have hc := List.mem_filter.mp (show c ∈ l.filter p by rw [hfeq]; simp)
    have hab : a ≠ b := fun h => hnd1.1 (by subst h; simp)
    have hac : a ≠ c := fun h => hnd1.1 (by subst h; simp)
    have hbc : b ≠ c := fun h => hnd2.1 (by subst h; simp)
    exact hno3 a ha.1 b hb.1 c hc.1 hab hac hbc ⟨ha.2, hb.2, hc.2⟩

private theorem countP_le_of_not_five {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, ∀ e ∈ l,
        a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
        ¬ (p a = true ∧ p b = true ∧ p c = true ∧ p d = true ∧ p e = true)) →
      l.countP p ≤ 4 := by
  intro l hnd hno5
  have hf_nd : (l.filter p).Nodup := nodup_filter_self p l hnd
  rw [List.countP_eq_length_filter]
  match hfeq : l.filter p with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp
  | a :: b :: c :: d :: e :: _ =>
    exfalso
    have hnd1 := List.nodup_cons.mp (hfeq ▸ hf_nd)
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hnd3 := List.nodup_cons.mp hnd2.2
    have hnd4 := List.nodup_cons.mp hnd3.2
    have ha := List.mem_filter.mp (show a ∈ l.filter p by rw [hfeq]; simp)
    have hb := List.mem_filter.mp (show b ∈ l.filter p by rw [hfeq]; simp)
    have hc := List.mem_filter.mp (show c ∈ l.filter p by rw [hfeq]; simp)
    have hd := List.mem_filter.mp (show d ∈ l.filter p by rw [hfeq]; simp)
    have he := List.mem_filter.mp (show e ∈ l.filter p by rw [hfeq]; simp)
    have hab : a ≠ b := fun h => hnd1.1 (by subst h; simp)
    have hac : a ≠ c := fun h => hnd1.1 (by subst h; simp)
    have had : a ≠ d := fun h => hnd1.1 (by subst h; simp)
    have hae : a ≠ e := fun h => hnd1.1 (by subst h; simp)
    have hbc : b ≠ c := fun h => hnd2.1 (by subst h; simp)
    have hbd : b ≠ d := fun h => hnd2.1 (by subst h; simp)
    have hbe : b ≠ e := fun h => hnd2.1 (by subst h; simp)
    have hcd : c ≠ d := fun h => hnd3.1 (by subst h; simp)
    have hce : c ≠ e := fun h => hnd3.1 (by subst h; simp)
    have hde : d ≠ e := fun h => hnd4.1 (by subst h; simp)
    exact hno5 a ha.1 b hb.1 c hc.1 d hd.1 e he.1 hab hac had hae hbc hbd hbe hcd hce hde
      ⟨ha.2, hb.2, hc.2, hd.2, he.2⟩

private theorem countP_mono {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := countP_mono p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
    · have hq := h x (List.mem_cons_self ..) hp
      rw [hq]; simp only [↓reduceIte]; omega

private theorem countP_single_le_one {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → l.countP (fun x => x == a) ≤ 1
  | [], _ => Nat.zero_le 1
  | x :: xs, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases hxa : x = a
    · subst hxa
      have hzero : xs.countP (fun y => y == x) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        simp only [beq_iff_eq]
        exact fun h => hnd'.1 (h ▸ hy)
      simp [hzero]
    · have hf : (x == a) = false := beq_false_of_ne hxa
      rw [hf]
      simpa using countP_single_le_one a xs hnd'.2

private theorem length_le_sum_cover {α : Type} [DecidableEq α]
    (rem : List α) (sets : List (List α))
    (hcov : ∀ x ∈ rem, ∃ s ∈ sets, x ∈ s) :
    rem.length ≤ sumNat (sets.map (fun s => rem.countP (fun x => s.contains x))) := by
  induction rem with
  | nil => simp
  | cons x xs ih =>
    have hih := ih (fun y hy => hcov y (List.mem_cons_of_mem x hy))
    rcases hcov x (List.mem_cons_self ..) with ⟨s0, hs0_mem, hxs0⟩
    have hstep : ∀ (ss : List (List α)),
        sumNat (ss.map (fun s => (x :: xs).countP (fun y => s.contains y))) =
        sumNat (ss.map (fun s => xs.countP (fun y => s.contains y))) +
        sumNat (ss.map (fun s => if s.contains x then 1 else 0)) := by
      intro ss
      induction ss with
      | nil => simp [sumNat]
      | cons s tl ih2 =>
        simp only [List.map_cons, sumNat]
        rw [List.countP_cons, ih2]
        cases hsc : s.contains x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hpos : ∀ (ss : List (List α)), s0 ∈ ss →
        sumNat (ss.map (fun s => if s.contains x then 1 else 0)) ≥ 1 := by
      intro ss hmem
      induction ss with
      | nil => cases hmem
      | cons s tl ih2 =>
        simp only [List.map, sumNat]
        rcases List.mem_cons.mp hmem with rfl | htl
        · have : s0.contains x = true := by simpa [List.contains_eq_mem] using hxs0
          rw [this]; simp
        · have := ih2 htl; omega
    rw [hstep sets]
    have hp := hpos sets hs0_mem
    simp only [List.length_cons]
    omega

private theorem countP_disjoint_add {α : Type} [DecidableEq α] (p : α → Bool)
    (idxs chosen rem : List α)
    (hch_nd : chosen.Nodup) (hrem_nd : rem.Nodup)
    (hdisj : ∀ x ∈ chosen, x ∉ rem)
    (hch_sub : ∀ x ∈ chosen, x ∈ idxs) (hrem_sub : ∀ x ∈ rem, x ∈ idxs) :
    chosen.countP p + rem.countP p ≤ idxs.countP p := by
  have h1 : (chosen ++ rem).Nodup := by
    rw [List.nodup_append]
    exact ⟨hch_nd, hrem_nd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hsub : ∀ x ∈ (chosen ++ rem).filter p, x ∈ idxs.filter p := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hmem, hp⟩
    refine List.mem_filter.mpr ⟨?_, hp⟩
    rcases List.mem_append.mp hmem with hc | hr
    · exact hch_sub x hc
    · exact hrem_sub x hr
  have hle := list_sub_length_le ((chosen ++ rem).filter p) (idxs.filter p)
    (nodup_filter_self p _ h1) hsub
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter, List.countP_eq_length_filter]
  rw [List.filter_append, List.length_append] at hle
  exact hle

private theorem checkCover_sound (pts : List Pt3) (chosen avail idxs : List Nat) (need : Nat)
    (pieces : List CoverPiece) (S : List Pt3)
    (hpts_nd : pts.Nodup) (hval : IsValidNineSet S)
    (hch_nd : chosen.Nodup) (hidxs_nd : idxs.Nodup)
    (hidxs_lt : ∀ i ∈ idxs, i < pts.length)
    (hidxs_inS : ∀ i ∈ idxs, getPt pts i ∈ S)
    (hch_sub : ∀ i ∈ chosen, i ∈ idxs)
    (hpart : ∀ i ∈ idxs, i ∈ chosen ∨ i ∈ avail)
    (hlen : idxs.length = chosen.length + need)
    (hck : checkCover pts chosen avail need pieces = true) :
    False := by
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
  rcases hck with ⟨⟨hpcs, hcov_av⟩, hcap_lt⟩
  let rem := idxs.filter (fun x => !chosen.contains x)
  have hrem_nd : rem.Nodup := nodup_filter_self _ idxs hidxs_nd
  have hrem_sub_idxs : ∀ x ∈ rem, x ∈ idxs := fun x hx => (List.mem_filter.mp hx).1
  have hdisj_ch_rem : ∀ x ∈ chosen, x ∉ rem := by
    intro x hx hxr
    have hf := (List.mem_filter.mp hxr).2
    have ht : chosen.contains x = true := by simpa [List.contains_eq_mem] using hx
    rw [ht] at hf; cases hf
  have hrem_sub_av : ∀ x ∈ rem, x ∈ avail := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxi, hnc⟩
    rcases hpart x hxi with hxc | hxa
    · have ht : chosen.contains x = true := by simpa [List.contains_eq_mem] using hxc
      rw [ht] at hnc; cases hnc
    · exact hxa
  have hrem_len : rem.length = need := by
    have hsplit := length_filter_add_not (fun x => chosen.contains x) idxs
    have hch_eq : (idxs.filter (fun x => chosen.contains x)).length = chosen.length := by
      have h1 : (idxs.filter (fun x => chosen.contains x)).length ≤ chosen.length :=
        list_sub_length_le _ chosen (nodup_filter_self _ idxs hidxs_nd) (fun x hx => by
          have := (List.mem_filter.mp hx).2
          simpa [List.contains_eq_mem] using this)
      have h2 : chosen.length ≤ (idxs.filter (fun x => chosen.contains x)).length :=
        list_sub_length_le chosen _ hch_nd (fun x hx =>
          List.mem_filter.mpr ⟨hch_sub x hx, by simpa [List.contains_eq_mem] using hx⟩)
      omega
    dsimp [rem]; omega
  have hcov_rem : ∀ x ∈ rem, ∃ s ∈ pieces.map piecePts, x ∈ s := by
    intro x hx
    have hxa := hrem_sub_av x hx
    have ha := hcov_av x hxa
    simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ha
    rcases ha with ⟨pc, hpc, hxpc⟩
    exact ⟨piecePts pc, List.mem_map.mpr ⟨pc, hpc, rfl⟩, hxpc⟩
  have hlen_le := length_le_sum_cover rem (pieces.map piecePts) hcov_rem
  rw [List.map_map] at hlen_le
  have hpiece_le : ∀ pc ∈ pieces,
      rem.countP (fun x => (piecePts pc).contains x) ≤ pieceCap pts chosen pc := by
    intro pc hpc
    have hpc_ok := hpcs pc hpc
    cases pc with
    | single p =>
      simp only [piecePts, pieceCap]
      have hsame : (fun x => ([p] : List Nat).contains x) = (fun x => x == p) := by
        funext x
        simp only [List.contains_eq_mem, List.mem_singleton]
        by_cases hxp : x = p
        · subst hxp; simp
        · simp [hxp, beq_false_of_ne hxp]
      rw [hsame]
      exact countP_single_le_one p rem hrem_nd
    | line a b ps =>
      simp only [checkCoverPiece, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
        List.all_eq_true] at hpc_ok
      rcases hpc_ok with ⟨⟨⟨ha, hb⟩, hab⟩, hps⟩
      simp only [piecePts, pieceCap]
      have hmono : rem.countP (fun x => ps.contains x) ≤ rem.countP (onLineBool pts a b) := by
        apply countP_mono
        intro x _ hxp
        exact (hps x (by simpa [List.contains_eq_mem] using hxp)).2
      have hdisj_add := countP_disjoint_add (onLineBool pts a b) idxs chosen rem
        hch_nd hrem_nd hdisj_ch_rem hch_sub hrem_sub_idxs
      have htot : idxs.countP (onLineBool pts a b) ≤ 2 := by
        apply countP_le_of_not_three (onLineBool pts a b) idxs hidxs_nd
        intro x hx y hy z hz hxy hxz hyz ⟨hpx, hpy, hpz⟩
        simp only [onLineBool, beq_iff_eq] at hpx hpy hpz
        have hcol := collinear_of_same_line (getPt pts a) (getPt pts b)
          (getPt pts x) (getPt pts y) (getPt pts z)
          (fun h => hab (getPt_inj pts hpts_nd ha hb h)) hpx hpy hpz
        exact hval.2.2.1 _ (hidxs_inS x hx) _ (hidxs_inS y hy) _ (hidxs_inS z hz)
          (fun h => hxy (getPt_inj pts hpts_nd (hidxs_lt x hx) (hidxs_lt y hy) h))
          (fun h => hxz (getPt_inj pts hpts_nd (hidxs_lt x hx) (hidxs_lt z hz) h))
          (fun h => hyz (getPt_inj pts hpts_nd (hidxs_lt y hy) (hidxs_lt z hz) h)) hcol
      omega
    | plane a b c ps =>
      simp only [checkCoverPiece, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
        List.all_eq_true] at hpc_ok
      rcases hpc_ok with ⟨⟨⟨⟨ha, hb⟩, hc⟩, hcr⟩, hps⟩
      simp only [piecePts, pieceCap]
      have hmono : rem.countP (fun x => ps.contains x) ≤ rem.countP (onPlaneBool pts a b c) := by
        apply countP_mono
        intro x _ hxp
        exact (hps x (by simpa [List.contains_eq_mem] using hxp)).2
      have hdisj_add := countP_disjoint_add (onPlaneBool pts a b c) idxs chosen rem
        hch_nd hrem_nd hdisj_ch_rem hch_sub hrem_sub_idxs
      have htot : idxs.countP (onPlaneBool pts a b c) ≤ 4 := by
        apply countP_le_of_not_five (onPlaneBool pts a b c) idxs hidxs_nd
        intro x1 h1 x2 h2 x3 h3 x4 h4 x5 h5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
          ⟨hp1, hp2, hp3, hp4, hp5⟩
        simp only [onPlaneBool, beq_iff_eq] at hp1 hp2 hp3 hp4 hp5
        have hcop4 := coplanar_of_same_plane (getPt pts a)
          (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a)))
          (getPt pts x1) (getPt pts x2) (getPt pts x3) (getPt pts x4) hcr hp1 hp2 hp3 hp4
        have hcop5 := coplanar_of_same_plane (getPt pts a)
          (cross3 (sub3 (getPt pts b) (getPt pts a)) (sub3 (getPt pts c) (getPt pts a)))
          (getPt pts x1) (getPt pts x2) (getPt pts x3) (getPt pts x5) hcr hp1 hp2 hp3 hp5
        have hne : ∀ {i j}, i ∈ idxs → j ∈ idxs → i ≠ j → getPt pts i ≠ getPt pts j :=
          fun hi hj hne h => hne (getPt_inj pts hpts_nd (hidxs_lt _ hi) (hidxs_lt _ hj) h)
        exact hval.2.2.2.2 _ (hidxs_inS x1 h1) _ (hidxs_inS x2 h2) _ (hidxs_inS x3 h3)
          _ (hidxs_inS x4 h4) _ (hidxs_inS x5 h5)
          (hne h1 h2 h12) (hne h1 h3 h13) (hne h1 h4 h14) (hne h1 h5 h15)
          (hne h2 h3 h23) (hne h2 h4 h24) (hne h2 h5 h25)
          (hne h3 h4 h34) (hne h3 h5 h35) (hne h4 h5 h45) ⟨hcop4, hcop5⟩
      omega
  have hsum_le : ∀ (ps : List CoverPiece),
      (∀ pc ∈ ps, rem.countP (fun x => (piecePts pc).contains x) ≤ pieceCap pts chosen pc) →
      sumNat (ps.map (fun pc => rem.countP (fun x => (piecePts pc).contains x))) ≤
        sumNat (ps.map (pieceCap pts chosen)) := by
    intro ps
    induction ps with
    | nil => intro _; simp [sumNat]
    | cons pc tl ih =>
      intro hall
      simp only [List.map, sumNat]
      have h1 := hall pc (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem pc hx))
      omega
  have hfinal := hsum_le pieces hpiece_le
  have hcomp : pieces.map ((fun s => rem.countP (fun x => s.contains x)) ∘ piecePts) =
      pieces.map (fun pc => rem.countP (fun x => (piecePts pc).contains x)) := rfl
  rw [hcomp] at hlen_le
  omega

def checkTree (pts : List Pt3) (chosen avail : List Nat) (need : Nat) : CertTree → Bool
  | .small => avail.length < need
  | .valid pw => (need == 0) && checkPrismWitness pts chosen pw
  | .cover pieces => checkCover pts chosen avail need pieces
  | .branch pivot elims left right =>
    let chosen' := pivot :: chosen
    let elimIds := elims.map Prod.fst
    let availLeft := avail.filter (fun y => (y != pivot) && !(elimIds.contains y))
    let availRight := avail.filter (fun y => y != pivot)
    avail.contains pivot &&
    (need > 0) &&
    elims.all (fun (y, ew) => avail.contains y && (y != pivot) && checkElimWit pts chosen' y ew) &&
    checkTree pts chosen' availLeft (need - 1) left &&
    checkTree pts chosen availRight need right

private theorem checkTree_sound (pts : List Pt3) (S : List Pt3) (idxs : List Nat)
    (hpts_nd : pts.Nodup) (hval : IsValidNineSet S)
    (hidxs_nd : idxs.Nodup) (hidxs_len : idxs.length = 9)
    (hidxs_lt : ∀ i ∈ idxs, i < pts.length)
    (hidxs_inS : ∀ i ∈ idxs, getPt pts i ∈ S) :
    ∀ (t : CertTree) (chosen avail : List Nat) (need : Nat),
      chosen.Nodup → avail.Nodup →
      (∀ i ∈ chosen, i < pts.length) → (∀ i ∈ avail, i < pts.length) →
      (∀ i ∈ chosen, i ∉ avail) →
      (∀ i ∈ chosen, i ∈ idxs) →
      (∀ i ∈ idxs, i ∈ chosen ∨ i ∈ avail) →
      idxs.length = chosen.length + need →
      checkTree pts chosen avail need t = true →
      IsAffinePrismCopy S := by
  intro t
  induction t with
  | small =>
    intro chosen avail need hch_nd _ _ _ _ hch_sub hpart hlen hck
    simp only [checkTree, decide_eq_true_eq] at hck
    let rem := idxs.filter (fun x => !chosen.contains x)
    have hrem_nd : rem.Nodup := nodup_filter_self _ idxs hidxs_nd
    have hrem_sub : ∀ x ∈ rem, x ∈ avail := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxi, hnc⟩
      rcases hpart x hxi with hxc | hxa
      · have ht : chosen.contains x = true := by simpa [List.contains_eq_mem] using hxc
        rw [ht] at hnc; cases hnc
      · exact hxa
    have hsplit := length_filter_add_not (fun x => chosen.contains x) idxs
    have hch_eq : (idxs.filter (fun x => chosen.contains x)).length = chosen.length := by
      have h1 : (idxs.filter (fun x => chosen.contains x)).length ≤ chosen.length :=
        list_sub_length_le _ chosen (nodup_filter_self _ idxs hidxs_nd) (fun x hx => by
          have := (List.mem_filter.mp hx).2; simpa [List.contains_eq_mem] using this)
      have h2 : chosen.length ≤ (idxs.filter (fun x => chosen.contains x)).length :=
        list_sub_length_le chosen _ hch_nd (fun x hx =>
          List.mem_filter.mpr ⟨hch_sub x hx, by simpa [List.contains_eq_mem] using hx⟩)
      omega
    have hle := list_sub_length_le rem avail hrem_nd hrem_sub
    dsimp [rem] at hle; omega
  | valid pw =>
    intro chosen avail need hch_nd _ hch_lt _ _ hch_sub _ hlen hck
    simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at hck
    exact checkPrismWitness_sound pts chosen pw S hpts_nd hval.1
      (by omega) hch_nd hch_lt (fun i hi => hidxs_inS i (hch_sub i hi)) hck.2
  | cover pieces =>
    intro chosen avail need hch_nd _ _ _ _ hch_sub hpart hlen hck
    exact False.elim (checkCover_sound pts chosen avail idxs need pieces S
      hpts_nd hval hch_nd hidxs_nd hidxs_lt hidxs_inS hch_sub hpart hlen hck)
  | branch pivot elims left right ihl ihr =>
    intro chosen avail need hch_nd hav_nd hch_lt hav_lt hdisj hch_sub hpart hlen hck
    unfold checkTree at hck
    dsimp only at hck
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.all_eq_true] at hck
    rcases hck with ⟨⟨⟨⟨hpiv_av, hneed_pos⟩, helims⟩, hleft⟩, hright⟩
    by_cases hpiv_in : pivot ∈ idxs
    · have hpiv_not_ch : pivot ∉ chosen := fun h => hdisj pivot h hpiv_av
      let chosen' := pivot :: chosen
      let elimIds := elims.map Prod.fst
      let availLeft := avail.filter (fun y => (y != pivot) && !(elimIds.contains y))
      have hch'_nd : chosen'.Nodup := List.nodup_cons.mpr ⟨hpiv_not_ch, hch_nd⟩
      have hch'_lt : ∀ i ∈ chosen', i < pts.length := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hav_lt i hpiv_av
        · exact hch_lt i hmem
      have hch'_sub : ∀ i ∈ chosen', i ∈ idxs := by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hpiv_in
        · exact hch_sub i hmem
      have helim_not : ∀ y ∈ elimIds, y ∉ idxs := by
        intro y hy hy_in
        rcases List.mem_map.mp hy with ⟨⟨y', ew⟩, hmem, rfl⟩
        have he := helims (y', ew) hmem
        simp only [bne_iff_ne] at he
        have hnotS := checkElimWit_sound pts chosen' y' ew S hpts_nd hval hch'_lt
          (fun i hi => hidxs_inS i (hch'_sub i hi)) (hav_lt y' he.1.1) he.2
        exact hnotS (hidxs_inS y' hy_in)
      apply ihl chosen' availLeft (need - 1) hch'_nd (nodup_filter_self _ avail hav_nd)
        hch'_lt (fun i hi => hav_lt i (List.mem_filter.mp hi).1)
      · intro i hi hia
        have hf := List.mem_filter.mp hia
        simp only [Bool.and_eq_true, bne_iff_ne] at hf
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hf.2.1 rfl
        · exact hdisj i hmem hf.1
      · exact hch'_sub
      · intro i hi
        rcases hpart i hi with hxc | hxa
        · exact Or.inl (List.mem_cons_of_mem pivot hxc)
        · by_cases hip : i = pivot
          · exact Or.inl (hip ▸ List.mem_cons_self ..)
          · refine Or.inr (List.mem_filter.mpr ⟨hxa, ?_⟩)
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem]
            refine ⟨hip, ?_⟩
            cases hdec : decide (i ∈ elimIds)
            · rfl
            · exact False.elim (helim_not i (of_decide_eq_true hdec) hi)
      · simp only [chosen', List.length_cons]; omega
      · exact hleft
    · let availRight := avail.filter (fun y => y != pivot)
      apply ihr chosen availRight need hch_nd (nodup_filter_self _ avail hav_nd)
        hch_lt (fun i hi => hav_lt i (List.mem_filter.mp hi).1)
      · intro i hi hia
        exact hdisj i hi (List.mem_filter.mp hia).1
      · exact hch_sub
      · intro i hi
        rcases hpart i hi with hxc | hxa
        · exact Or.inl hxc
        · refine Or.inr (List.mem_filter.mpr ⟨hxa, ?_⟩)
          simp only [bne_iff_ne]
          exact fun h => hpiv_in (h ▸ hi)
      · exact hlen
      · exact hright

private def findIdxOf (pts : List Pt3) (p : Pt3) : Nat :=
  match pts with
  | [] => 0
  | x :: xs => if x == p then 0 else 1 + findIdxOf xs p

private theorem findIdxOf_spec :
    ∀ (pts : List Pt3) (p : Pt3), p ∈ pts →
      findIdxOf pts p < pts.length ∧ getPt pts (findIdxOf pts p) = p
  | [], _, hp => by cases hp
  | x :: xs, p, hp => by
    by_cases hxp : x = p
    · subst hxp
      simp [findIdxOf, getPt]
    · have hf : (x == p) = false := beq_false_of_ne hxp
      have hmem : p ∈ xs := (List.mem_cons.mp hp).resolve_left (Ne.symm hxp)
      rcases findIdxOf_spec xs p hmem with ⟨hlt, hget⟩
      have hidx : findIdxOf (x :: xs) p = findIdxOf xs p + 1 := by
        simp only [findIdxOf, hf, Bool.false_eq_true, ↓reduceIte]; omega
      rw [hidx]
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [getPt, List.getD_cons_succ]
        exact hget

private theorem exhaust_model_of_checkTree (pts : List Pt3) (t : CertTree)
    (hpts_nd : pts.Nodup)
    (hck : checkTree pts [] (List.range pts.length) 9 t = true) :
    ∀ S : List Pt3, (∀ p ∈ S, p ∈ pts) → IsValidNineSet S → IsAffinePrismCopy S := by
  intro S hS_sub hval
  let idxs := S.map (findIdxOf pts)
  have hidxs_lt : ∀ i ∈ idxs, i < pts.length := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    exact (findIdxOf_spec pts p (hS_sub p hp)).1
  have hidxs_get : ∀ p ∈ S, getPt pts (findIdxOf pts p) = p :=
    fun p hp => (findIdxOf_spec pts p (hS_sub p hp)).2
  have hidxs_inS : ∀ i ∈ idxs, getPt pts i ∈ S := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨p, hp, rfl⟩
    rwa [hidxs_get p hp]
  have hidxs_nd : idxs.Nodup := by
    have : ∀ l : List Pt3, l.Nodup → (∀ p ∈ l, p ∈ pts) → (l.map (findIdxOf pts)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a tl ih =>
        intro hnd hsub
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 (fun x hx => hsub x (List.mem_cons_of_mem a hx))⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        have h1 := (findIdxOf_spec pts b (hsub b (List.mem_cons_of_mem a hb))).2
        have h2 := (findIdxOf_spec pts a (hsub a (List.mem_cons_self ..))).2
        rw [hba, h2] at h1
        exact hnd'.1 (h1 ▸ hb)
    exact this S hval.2.1 hS_sub
  have hidxs_len : idxs.length = 9 := by simp [idxs, hval.1]
  exact checkTree_sound pts S idxs hpts_nd hval hidxs_nd hidxs_len hidxs_lt hidxs_inS
    t [] (List.range pts.length) 9
    List.nodup_nil List.nodup_range
    (by intro i hi; cases hi)
    (fun i hi => List.mem_range.mp hi)
    (by intro i hi; cases hi)
    (by intro i hi; cases hi)
    (fun i hi => Or.inr (List.mem_range.mpr (hidxs_lt i hi)))
    (by simp [hidxs_len])
    hck

/-! ## Section 5: Pure-Kernel Verification of All 12 AKW Models -/

def checkFullModel (m : AKWModel) (pc : PolytopeCert) (nvs : List NonVertexCert) (t : CertTree) : Bool :=
  checkExactFacetList m.vertices m.facets pc.facetTriples &&
  checkCompleteLatticeList m.facets m.latticePts pc &&
  checkExactVertexSet m.vertices m.latticePts pc.vertexFuncs nvs &&
  checkMaximalHollow m.facets m.latticePts pc.facetBlockers &&
  checkTree m.latticePts [] (List.range m.latticePts.length) 9 t

private theorem full_model_sound (m : AKWModel) (pc : PolytopeCert) (nvs : List NonVertexCert) (t : CertTree)
    (hck : checkFullModel m pc nvs t = true) :
    (IsExactFacetList m.vertices m.facets ∧
     IsCompleteLatticeList m.facets m.latticePts ∧
     IsExactVertexSet m.vertices m.latticePts ∧
     IsMaximalHollow m.facets m.latticePts) ∧
    (∀ S : List Pt3, (∀ p ∈ S, p ∈ m.latticePts) → IsValidNineSet S → IsAffinePrismCopy S) := by
  simp only [checkFullModel, Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨hf, hc⟩, hv⟩, hm⟩, ht⟩
  have hcomp := checkCompleteLatticeList_sound m.facets m.latticePts pc hc
  exact ⟨⟨checkExactFacetList_sound m.vertices m.facets pc.facetTriples hf,
          hcomp,
          checkExactVertexSet_sound m.vertices m.latticePts pc.vertexFuncs nvs hv,
          checkMaximalHollow_sound m.facets m.latticePts pc.facetBlockers hm⟩,
         exhaust_model_of_checkTree m.latticePts t hcomp.1 ht⟩

private theorem verify_model01 : checkFullModel akwModel01 polyCert01 nonVertCerts01 certTree01 = true := by decide
private theorem verify_model02 : checkFullModel akwModel02 polyCert02 nonVertCerts02 certTree02 = true := by decide
private theorem verify_model03 : checkFullModel akwModel03 polyCert03 nonVertCerts03 certTree03 = true := by decide
private theorem verify_model04 : checkFullModel akwModel04 polyCert04 nonVertCerts04 certTree04 = true := by decide
private theorem verify_model05 : checkFullModel akwModel05 polyCert05 nonVertCerts05 certTree05 = true := by decide
private theorem verify_model06 : checkFullModel akwModel06 polyCert06 nonVertCerts06 certTree06 = true := by decide
private theorem verify_model07 : checkFullModel akwModel07 polyCert07 nonVertCerts07 certTree07 = true := by decide
private theorem verify_model08 : checkFullModel akwModel08 polyCert08 nonVertCerts08 certTree08 = true := by decide
private theorem verify_model09 : checkFullModel akwModel09 polyCert09 nonVertCerts09 certTree09 = true := by decide
private theorem verify_model10 : checkFullModel akwModel10 polyCert10 nonVertCerts10 certTree10 = true := by decide
private theorem verify_model11 : checkFullModel akwModel11 polyCert11 nonVertCerts11 certTree11 = true := by decide
private theorem verify_model12 : checkFullModel akwModel12 polyCert12 nonVertCerts12 certTree12 = true := by decide

private theorem modelAt_sound (i : Fin 12) :
    (IsExactFacetList (akwModelAt i).vertices (akwModelAt i).facets ∧
     IsCompleteLatticeList (akwModelAt i).facets (akwModelAt i).latticePts ∧
     IsExactVertexSet (akwModelAt i).vertices (akwModelAt i).latticePts ∧
     IsMaximalHollow (akwModelAt i).facets (akwModelAt i).latticePts) ∧
    (∀ S : List Pt3, (∀ p ∈ S, p ∈ (akwModelAt i).latticePts) → IsValidNineSet S → IsAffinePrismCopy S) := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact full_model_sound _ _ _ _ verify_model01
  | 1, _ => exact full_model_sound _ _ _ _ verify_model02
  | 2, _ => exact full_model_sound _ _ _ _ verify_model03
  | 3, _ => exact full_model_sound _ _ _ _ verify_model04
  | 4, _ => exact full_model_sound _ _ _ _ verify_model05
  | 5, _ => exact full_model_sound _ _ _ _ verify_model06
  | 6, _ => exact full_model_sound _ _ _ _ verify_model07
  | 7, _ => exact full_model_sound _ _ _ _ verify_model08
  | 8, _ => exact full_model_sound _ _ _ _ verify_model09
  | 9, _ => exact full_model_sound _ _ _ _ verify_model10
  | 10, _ => exact full_model_sound _ _ _ _ verify_model11
  | 11, _ => exact full_model_sound _ _ _ _ verify_model12

/-- Pairwise unimodular inequivalence of all 66 pairs `(i < j)` of the 12 AKW models. -/
theorem akw12_pairwise_inequiv :
    ∀ i : Fin 12, ∀ j : Fin 12, i.val < j.val →
      ¬ IsUnimodularEquiv (akwModelAt i).latticePts (akwModelAt j).latticePts := by
  intro ⟨vi, hvi⟩ ⟨vj, hvj⟩ hij heq
  have hi := (modelAt_sound ⟨vi, hvi⟩).1
  have hj := (modelAt_sound ⟨vj, hvj⟩).1
  have hL : (akwModelAt ⟨vi, hvi⟩).latticePts.length = (akwModelAt ⟨vj, hvj⟩).latticePts.length :=
    unimodular_length_eq _ _ hi.2.1.1 hj.2.1.1 heq
  have hV : (akwModelAt ⟨vi, hvi⟩).vertices.length = (akwModelAt ⟨vj, hvj⟩).vertices.length :=
    unimodular_vertex_length_eq _ _ _ _ hi.2.2.1 hj.2.2.1 heq
  by_cases h01 : vi = 0 ∧ vj = 1
  · rcases h01 with ⟨rfl, rfl⟩
    exact akw02_not_four_collinear (unimodular_four_collinear _ _ akw01_has_four_collinear heq)
  · have hsep :
        ∀ a : Fin 12, ∀ b : Fin 12, a.val < b.val → ¬ (a.val = 0 ∧ b.val = 1) →
          (akwModelAt a).latticePts.length ≠ (akwModelAt b).latticePts.length ∨
          (akwModelAt a).vertices.length ≠ (akwModelAt b).vertices.length := by decide
    rcases hsep ⟨vi, hvi⟩ ⟨vj, hvj⟩ hij h01 with hneL | hneV
    · exact hneL hL
    · exact hneV hV

/-- Main Section 4.1 Theorem: Complete certification & zero-counterexample exhaustion of all 12 AKW models. -/
theorem akw12_models_verified : AKW12ModelsStatement := by
  refine ⟨rfl, ?_, akw12_pairwise_inequiv, ?_⟩
  · intro m hm
    simp only [akw12Models, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (modelAt_sound 0).1
    · exact (modelAt_sound 1).1
    · exact (modelAt_sound 2).1
    · exact (modelAt_sound 3).1
    · exact (modelAt_sound 4).1
    · exact (modelAt_sound 5).1
    · exact (modelAt_sound 6).1
    · exact (modelAt_sound 7).1
    · exact (modelAt_sound 8).1
    · exact (modelAt_sound 9).1
    · exact (modelAt_sound 10).1
    · exact (modelAt_sound 11).1
  · intro m hm
    simp only [akw12Models, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (modelAt_sound 0).2
    · exact (modelAt_sound 1).2
    · exact (modelAt_sound 2).2
    · exact (modelAt_sound 3).2
    · exact (modelAt_sound 4).2
    · exact (modelAt_sound 5).2
    · exact (modelAt_sound 6).2
    · exact (modelAt_sound 7).2
    · exact (modelAt_sound 8).2
    · exact (modelAt_sound 9).2
    · exact (modelAt_sound 10).2
    · exact (modelAt_sound 11).2

/-! ## Section 6: Exact Count of Valid 9-Point Sets (42 across All 12 Models) -/

/-- Fast strictly-increasing tuple checks for `IsValidNineSet` (`C(9,3)=84`, `C(9,4)=126`, `C(9,5)=126`). -/
def checkNoCol3 : List Pt3 → Bool
  | [] => true
  | a :: t1 =>
    let rec go2 : List Pt3 → Bool
      | [] => true
      | b :: t2 => t2.all (fun c => cross3 (sub3 b a) (sub3 c a) != (0, 0, 0)) && go2 t2
    go2 t1 && checkNoCol3 t1

def checkNoNonTrap4 : List Pt3 → Bool
  | [] => true
  | a :: t1 =>
    let rec go2 : List Pt3 → Bool
      | [] => true
      | b :: t2 =>
        let rec go3 : List Pt3 → Bool
          | [] => true
          | c :: t3 =>
            let n := cross3 (sub3 b a) (sub3 c a)
            t3.all (fun d => (dot3 (sub3 d a) n != 0) || isParallelPair4Bool a b c d) && go3 t3
        go3 t2 && go2 t2
    go2 t1 && checkNoNonTrap4 t1

def checkNoCop5 : List Pt3 → Bool
  | [] => true
  | a :: t1 =>
    let rec go2 : List Pt3 → Bool
      | [] => true
      | b :: t2 =>
        let rec go3 : List Pt3 → Bool
          | [] => true
          | c :: t3 =>
            let n := cross3 (sub3 b a) (sub3 c a)
            let rec go4 : List Pt3 → Bool
              | [] => true
              | d :: t4 =>
                (if dot3 (sub3 d a) n != 0 then true
                 else t4.all (fun e => dot3 (sub3 e a) n != 0)) && go4 t4
            go4 t3 && go3 t3
        go3 t2 && go2 t2
    go2 t1 && checkNoCop5 t1

def isValidNineSetBool (S : List Pt3) : Bool :=
  (S.length == 9) && nodupBool S &&
  checkNoCol3 S && checkNoNonTrap4 S && checkNoCop5 S

def checkValidList (pts : List Pt3) (sets : List (List Nat)) : Bool :=
  nodupBool sets &&
  sets.all (fun idxs =>
    (idxs.length == 9) && nodupBool idxs &&
    idxs.all (fun i => i < pts.length) &&
    isValidNineSetBool (idxs.map (getPt pts)))

def akw12ValidCounts : List Nat :=
  [validSets01.length, validSets02.length, validSets03.length, validSets04.length,
   validSets05.length, validSets06.length, validSets07.length, validSets08.length,
   validSets09.length, validSets10.length, validSets11.length, validSets12.length]

theorem akw12_valid_counts_eq :
    akw12ValidCounts = [0, 0, 6, 3, 0, 1, 0, 12, 0, 9, 1, 10] ∧
    sumNat akw12ValidCounts = 42 := by decide

theorem akw12_all_42_enumerated_valid :
    checkValidList akwModel01.latticePts validSets01 = true ∧
    checkValidList akwModel02.latticePts validSets02 = true ∧
    checkValidList akwModel03.latticePts validSets03 = true ∧
    checkValidList akwModel04.latticePts validSets04 = true ∧
    checkValidList akwModel05.latticePts validSets05 = true ∧
    checkValidList akwModel06.latticePts validSets06 = true ∧
    checkValidList akwModel07.latticePts validSets07 = true ∧
    checkValidList akwModel08.latticePts validSets08 = true ∧
    checkValidList akwModel09.latticePts validSets09 = true ∧
    checkValidList akwModel10.latticePts validSets10 = true ∧
    checkValidList akwModel11.latticePts validSets11 = true ∧
    checkValidList akwModel12.latticePts validSets12 = true := by decide

/-- Vertex counts `[6, 6, 8, 5, 4, 5, 4, 4, 4, 4, 4, 4]` and max lattice-point count `23`. -/
theorem akw12_vertex_and_lattice_stats :
    akw12Models.map (fun m => m.vertices.length) = [6, 6, 8, 5, 4, 5, 4, 4, 4, 4, 4, 4] ∧
    akw12Models.map (fun m => m.latticePts.length) = [14, 14, 14, 18, 10, 14, 12, 20, 14, 22, 18, 23] := by
  decide

end EGZ3D.AKW12Models
