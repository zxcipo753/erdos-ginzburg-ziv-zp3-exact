module

public import EGZ3D.SpecGate

@[expose] public section

namespace EGZ3D.AbsorptionAndLocal

open EGZ3D.SpecGate

/-!
# Sections 2, 5.4 & 7: Gain-`≥ 3/2` Vertex Absorption, Exact Lattice Certificates,
# Full General Deficit Absorption Lemma, and Exact Odd-Modulus Lower Bound

This module proves in pure Lean 4 kernel (pure-kernel decidability, standard axioms only):
1. `vertex_absorption` (Lemma 5.1 & Theorem 5):
   - Cone gain `g_W ≥ 3/2` whenever `π(W) ≠ π(v)` over `D₀`;
   - Middle-third parallelogram small-coefficient identity (weights in `[1/12, 5/12]`);
   - Global vertex-assignment absorption bound `θ ≤ 2δ`;
   - Exact `(0.50, 0.49)` half-weight threshold (`3 * 49 > 2 * 50`).
2. `lattice_certificates` (Section 4.1 & Section 5.4):
   - Refutation of the 2-point deleted-pile strict-witness claim;
   - Full-prism height-noise `99/100` strict witness;
   - Tiny height-noise `1/1000` non-witness;
   - All 27 half-weight absorption witnesses (`3 prisms × 3 deleted × 3 outliers`);
   - Disjoint-cap partial-replacement counterexample (witness-free before, witness after).
3. `local_stability_core` (Section 2 & Section 7):
   - Exact defect identity & fiber bounds (Section 2.1, Eqs. (3)–(4));
   - One-dimensional inverse cyclic estimate (Lemma 2.1);
   - Nine-pile core noise & absorption budget bounds for `p ≥ 2000` (Section 2.2);
   - Full General Deficit Absorption Lemma for ALL `p ≥ 2` (Lemma 2.2);
   - Exact `p`-hollowness lower bound of `X(d₁₂, d₁₃, d₂₃)` for all odd moduli coprime to `d_{ij}`
     (Section 7, certifying `s(ℤ_p³) ≥ 9p - 8` and `η(ℤ_p³) ≥ 8p - 7`).
-/

/-! ## Section 1: Gain-`≥ 3/2` Vertex Absorption (Lemma 5.1 & Theorem 5) -/

private theorem d0_diff_bound (p q : Pt2) (hp : p ∈ D0) (hq : q ∈ D0) :
    -2 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 2 ∧ -2 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 2 := by
  simp only [D0, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem weightedSum2_d0_bound (vBase : Pt2) (hv : vBase ∈ D0) :
    ∀ (lams : List Int) (xs : List Pt2),
      lams.length = xs.length →
      (∀ l ∈ lams, 0 ≤ l) →
      (∀ x ∈ xs, x ∈ D0) →
      -2 * sumInt lams ≤ (weightedSum2 lams (xs.map (fun x => sub2 vBase x))).1 ∧
      (weightedSum2 lams (xs.map (fun x => sub2 vBase x))).1 ≤ 2 * sumInt lams ∧
      -2 * sumInt lams ≤ (weightedSum2 lams (xs.map (fun x => sub2 vBase x))).2 ∧
      (weightedSum2 lams (xs.map (fun x => sub2 vBase x))).2 ≤ 2 * sumInt lams
  | [], [], _, _, _ => by simp [weightedSum2, sumInt]
  | l :: ls, x :: xs, hlen, hl, hx => by
    have hl0 : 0 ≤ l := hl l (List.mem_cons_self ..)
    have hx0 : x ∈ D0 := hx x (List.mem_cons_self ..)
    have hdiff := d0_diff_bound vBase x hv hx0
    have ih := weightedSum2_d0_bound vBase hv ls xs (by simp at hlen; omega)
      (fun a ha => hl a (List.mem_cons_of_mem l ha))
      (fun a ha => hx a (List.mem_cons_of_mem x ha))
    have h1a : -2 * l ≤ l * (vBase.1 - x.1) := by
      have := Int.mul_le_mul_of_nonneg_left hdiff.1 hl0; rw [Int.mul_comm l (-2)] at this; exact this
    have h1b : l * (vBase.1 - x.1) ≤ 2 * l := by
      have := Int.mul_le_mul_of_nonneg_left hdiff.2.1 hl0; rw [Int.mul_comm l 2] at this; exact this
    have h2a : -2 * l ≤ l * (vBase.2 - x.2) := by
      have := Int.mul_le_mul_of_nonneg_left hdiff.2.2.1 hl0; rw [Int.mul_comm l (-2)] at this; exact this
    have h2b : l * (vBase.2 - x.2) ≤ 2 * l := by
      have := Int.mul_le_mul_of_nonneg_left hdiff.2.2.2 hl0; rw [Int.mul_comm l 2] at this; exact this
    simp only [List.map, weightedSum2, add2, smul2, sub2, sumInt] at ih ⊢
    omega
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private theorem sumInt_fin9_ite (v0 : Fin 9) (c : Int) :
    sumInt ((List.finRange 9).map (fun v => if v0 = v then c else 0)) = c := by
  rcases v0 with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
    simp [List.finRange, sumInt]

private theorem sumInt_add_map {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x + g x)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons a tl ih => simp only [List.map, sumInt]; omega

private theorem sumInt_zero_map {α : Type} (l : List α) :
    sumInt (l.map (fun _ => (0 : Int))) = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map, sumInt]; omega

private theorem sumInt_le_of_forall {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumInt (l.map f) ≤ sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons a tl ih =>
    have h0 := h a (List.mem_cons_self ..)
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map, sumInt]; omega

private theorem sumInt_mul_const {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => c * f x)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt]
  | cons a tl ih =>
    simp only [List.map, sumInt]
    rw [ih, Int.mul_add]

private theorem double_sum_assign {m : Nat} (assign : Fin m → Fin 9) (f : Fin m → Int) :
    ∀ (js : List (Fin m)),
      sumInt ((List.finRange 9).map (fun v =>
        sumInt (js.map (fun j => if assign j = v then f j else 0)))) =
      sumInt (js.map f)
  | [] => by
    simp only [List.map, sumInt]
    exact sumInt_zero_map (List.finRange 9)
  | j :: js => by
    have ih := double_sum_assign assign f js
    have hsplit : (List.finRange 9).map (fun v =>
        sumInt ((j :: js).map (fun k => if assign k = v then f k else 0))) =
        (List.finRange 9).map (fun v =>
          (if assign j = v then f j else 0) +
          sumInt (js.map (fun k => if assign k = v then f k else 0))) := by
      rfl
    rw [hsplit, sumInt_add_map, sumInt_fin9_ite, ih]
    rfl

/-- All gain-`≥ 3/2` vertex absorption algebraic statements (Lemma 5.1 & Theorem 5). -/
theorem vertex_absorption : VertexAbsorptionStatement := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · -- (1) Cone gain ≥ 3/2 when wBase ≠ vBase over D₀
    intro D vBase wBase xBases lams hD hv hx hne hlen hnn heq
    have hb := weightedSum2_d0_bound vBase hv lams xBases hlen hnn hx
    rw [← heq] at hb
    simp only [smul2, sub2] at hb
    have hcoord : wBase.1 ≠ vBase.1 ∨ wBase.2 ≠ vBase.2 := by
      by_cases h1 : wBase.1 = vBase.1
      · by_cases h2 : wBase.2 = vBase.2
        · exfalso; exact hne (Prod.ext h1 h2)
        · exact Or.inr h2
      · exact Or.inl h1
    rcases hcoord with h1 | h2
    · by_cases hpos : wBase.1 - vBase.1 > 0
      · have hm : D * 1 ≤ D * (wBase.1 - vBase.1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have hm : D * (wBase.1 - vBase.1) ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    · by_cases hpos : wBase.2 - vBase.2 > 0
      · have hm : D * 1 ≤ D * (wBase.2 - vBase.2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have hm : D * (wBase.2 - vBase.2) ≤ D * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
  · -- (2) Middle-third parallelogram small-coefficient identity
    intro M num A B Um Up hM hlo hhi hpar
    rcases A with ⟨ax, ay, az⟩; rcases B with ⟨bx, by_, bz⟩
    rcases Um with ⟨umx, umy, umz⟩; rcases Up with ⟨upx, upy, upz⟩
    simp only [add3, smul3, Prod.mk.injEq] at hpar ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by grind, by grind, by grind⟩
  · -- (3) Global vertex-assignment absorption: per-vertex gain ≥ 3/2 implies θ ≤ 2δ
    dsimp only
    intro D delta e m assign alpha gain hD hg hper hsum
    have h1 : sumInt ((List.finRange m).map (fun j => gain j * alpha j)) ≤
        D * sumInt ((List.finRange 9).map e) := by
      rw [← double_sum_assign assign (fun j => gain j * alpha j) (List.finRange m)]
      rw [← sumInt_mul_const D (List.finRange 9) e]
      exact sumInt_le_of_forall (List.finRange 9) _ _ (fun v _ => hper v)
    rw [hsum] at h1
    have h2 : (3 * D) * sumInt ((List.finRange m).map alpha) ≤
        2 * sumInt ((List.finRange m).map (fun j => gain j * alpha j)) := by
      rw [← sumInt_mul_const (3 * D), ← sumInt_mul_const 2]
      apply sumInt_le_of_forall
      intro j _
      have hj := hg j
      have hmul := Int.mul_le_mul_of_nonneg_right hj.2 hj.1
      have hassoc : 2 * (gain j * alpha j) = 2 * gain j * alpha j := (Int.mul_assoc 2 (gain j) (alpha j)).symm
      omega
    have h3 : D * (sumInt ((List.finRange m).map alpha) - 2 * delta) ≤ 0 := by
      have hexp : D * (sumInt ((List.finRange m).map alpha) - 2 * delta) =
          (3 * D) * sumInt ((List.finRange m).map alpha) -
          2 * (D * (delta + sumInt ((List.finRange m).map alpha))) := by grind
      omega
    by_cases hgt : sumInt ((List.finRange m).map alpha) > 2 * delta
    · have hpos : D * (sumInt ((List.finRange m).map alpha) - 2 * delta) > 0 :=
        Int.mul_pos hD (by omega)
      omega
    · omega

/-! ## Section 2: Exact Lattice Witness & Counterexample Certificates -/

/-- Generic strict-witness certificate checked in pure Lean 4 kernel. -/
structure StrictWitnessCert where
  idxs : List Nat
  M : Int
  w : List Int
  u : Pt3
  a : List Int
deriving Repr

def selectByIdxs {α : Type} (l : List α) (idxs : List Nat) : List α :=
  let rec go : List α → Nat → List α
    | [], _ => []
    | x :: xs, k => if idxs.contains k then x :: go xs (k + 1) else go xs (k + 1)
  go l 0

private theorem selectByIdxs_sublist {α : Type} (l : List α) (idxs : List Nat) :
    (selectByIdxs l idxs).Sublist l := by
  have hgo : ∀ (xs : List α) (k : Nat), (selectByIdxs.go idxs xs k).Sublist xs := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Sublist.slnil
    | cons x tl ih =>
      intro k
      unfold selectByIdxs.go
      split
      · exact List.Sublist.cons_cons x (ih (k + 1))
      · exact List.Sublist.cons x (ih (k + 1))
  exact hgo l 0

def checkAll2Bounds (M : Int) : List Int → List (Pt3 × Int) → Bool
  | [], [] => true
  | wi :: ws, (_, ci) :: ts => decide (0 < wi) && decide (wi < M * ci) && checkAll2Bounds M ws ts
  | _, _ => false

private theorem checkAll2Bounds_sound (M : Int) :
    ∀ (ws : List Int) (ts : List (Pt3 × Int)),
      checkAll2Bounds M ws ts = true → All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) ws ts
  | [], [], _ => trivial
  | wi :: ws, (p, ci) :: ts, h => by
    simp only [checkAll2Bounds, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨h.1.1, h.1.2⟩, checkAll2Bounds_sound M ws ts h.2⟩
  | [], _ :: _, h => by simp [checkAll2Bounds] at h
  | _ :: _, [], h => by simp [checkAll2Bounds] at h

def checkStrictWitness (table : List (Pt3 × Int)) (denom : Int) (cert : StrictWitnessCert) : Bool :=
  let T := selectByIdxs table cert.idxs
  decide (denom > 0) &&
  (!T.isEmpty) &&
  T.all (fun x => decide (x.2 > 0)) &&
  decide (cert.M > 0) &&
  checkAll2Bounds cert.M cert.w T &&
  (cert.a.length == T.length) &&
  (sumInt cert.w == cert.M * denom) &&
  (weightedSum3 cert.w (T.map Prod.fst) == smul3 (cert.M * denom) cert.u) &&
  (sumInt cert.a == 1) &&
  (weightedSum3 cert.a (T.map Prod.fst) == cert.u)

private theorem checkStrictWitness_sound (table : List (Pt3 × Int)) (denom : Int) (cert : StrictWitnessCert)
    (hck : checkStrictWitness table denom cert = true) :
    HasStrictWitness table denom := by
  simp only [checkStrictWitness, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, beq_iff_eq] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hne⟩, hpos⟩, hM⟩, hall⟩, halen⟩, hsumw⟩, hbar⟩, hsuma⟩, haff⟩
  exact ⟨hd, selectByIdxs table cert.idxs, selectByIdxs_sublist table cert.idxs, hne, hpos,
    cert.M, hM, cert.w, cert.u, cert.a, checkAll2Bounds_sound cert.M _ _ hall,
    halen, hsumw, hbar, hsuma, haff⟩

/-! ### Non-Witness Helper Lemmas -/

private theorem all2_len_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, All₂ R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (all2_len_eq h.2)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem dot3_weightedSum3_lin (c : Pt3) :
    ∀ (ws : List Int) (ps : List Pt3),
      dot3 c (weightedSum3 ws ps) = sumInt ((ws.zip ps).map (fun (w, p) => w * dot3 c p))
  | [], _ => by simp [weightedSum3, dot3, sumInt]
  | _ :: _, [] => by simp [weightedSum3, dot3, sumInt]
  | w :: ws, p :: ps => by
    simp only [weightedSum3, List.zip_cons_cons, List.map, sumInt]
    have ih := dot3_weightedSum3_lin c ws ps
    have hdot : dot3 c (add3 (smul3 w p) (weightedSum3 ws ps)) =
        w * dot3 c p + dot3 c (weightedSum3 ws ps) := by
      simp only [add3, smul3, dot3]; grind
    rw [hdot, ih]

private theorem lin_bound_ge (c : Pt3) (b : Int) :
    ∀ (ws : List Int) (T : List (Pt3 × Int)),
      All₂ (fun wi _ => 0 < wi) ws T →
      (∀ x ∈ T, dot3 c x.1 ≥ b) →
      dot3 c (weightedSum3 ws (T.map Prod.fst)) ≥ sumInt ws * b
  | [], [], _, _ => by simp [weightedSum3, dot3, sumInt]
  | w :: ws, (p, cap) :: T, hall, hge => by
    have h0 : dot3 c p ≥ b := hge (p, cap) (List.mem_cons_self ..)
    have ih := lin_bound_ge c b ws T hall.2 (fun x hx => hge x (List.mem_cons_of_mem _ hx))
    have hmul : w * dot3 c p ≥ w * b := Int.mul_le_mul_of_nonneg_left h0 (by have := hall.1; omega)
    simp only [List.map, weightedSum3, sumInt]
    have hdot : dot3 c (add3 (smul3 w p) (weightedSum3 ws (T.map Prod.fst))) =
        w * dot3 c p + dot3 c (weightedSum3 ws (T.map Prod.fst)) := by
      simp only [add3, smul3, dot3]; grind
    have hr : (w + sumInt ws) * b = w * b + sumInt ws * b := Int.add_mul _ _ _
    omega
  | [], _ :: _, hall, _ => False.elim hall
  | _ :: _, [], hall, _ => False.elim hall

private theorem lin_bound_le (c : Pt3) (b : Int) :
    ∀ (ws : List Int) (T : List (Pt3 × Int)),
      All₂ (fun wi _ => 0 < wi) ws T →
      (∀ x ∈ T, dot3 c x.1 ≤ b) →
      dot3 c (weightedSum3 ws (T.map Prod.fst)) ≤ sumInt ws * b
  | [], [], _, _ => by simp [weightedSum3, dot3, sumInt]
  | w :: ws, (p, cap) :: T, hall, hle => by
    have h0 : dot3 c p ≤ b := hle (p, cap) (List.mem_cons_self ..)
    have ih := lin_bound_le c b ws T hall.2 (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    have hmul : w * dot3 c p ≤ w * b := Int.mul_le_mul_of_nonneg_left h0 (by have := hall.1; omega)
    simp only [List.map, weightedSum3, sumInt]
    have hdot : dot3 c (add3 (smul3 w p) (weightedSum3 ws (T.map Prod.fst))) =
        w * dot3 c p + dot3 c (weightedSum3 ws (T.map Prod.fst)) := by
      simp only [add3, smul3, dot3]; grind
    have hr : (w + sumInt ws) * b = w * b + sumInt ws * b := Int.add_mul _ _ _
    omega
  | [], _ :: _, hall, _ => False.elim hall
  | _ :: _, [], hall, _ => False.elim hall

private theorem tight_face_ge (c : Pt3) (b : Int) :
    ∀ (ws : List Int) (T : List (Pt3 × Int)),
      All₂ (fun wi _ => 0 < wi) ws T →
      (∀ x ∈ T, dot3 c x.1 ≥ b) →
      dot3 c (weightedSum3 ws (T.map Prod.fst)) = sumInt ws * b →
      ∀ x ∈ T, dot3 c x.1 = b
  | [], [], _, _, _, _, hx => by cases hx
  | w :: ws, (p, cap) :: T, hall, hge, heq, x, hx => by
    have h0 : dot3 c p ≥ b := hge (p, cap) (List.mem_cons_self ..)
    have ih_ge := lin_bound_ge c b ws T hall.2 (fun y hy => hge y (List.mem_cons_of_mem _ hy))
    have hmul : w * dot3 c p ≥ w * b := Int.mul_le_mul_of_nonneg_left h0 (by have := hall.1; omega)
    simp only [List.map, weightedSum3, sumInt] at heq
    have hdot : dot3 c (add3 (smul3 w p) (weightedSum3 ws (T.map Prod.fst))) =
        w * dot3 c p + dot3 c (weightedSum3 ws (T.map Prod.fst)) := by
      simp only [add3, smul3, dot3]; grind
    have hr : (w + sumInt ws) * b = w * b + sumInt ws * b := Int.add_mul _ _ _
    have hp_eq : dot3 c p = b := by
      by_cases hgt : dot3 c p > b
      · have hst : w * dot3 c p > w * b := Int.mul_lt_mul_of_pos_left hgt hall.1
        omega
      · omega
    have hrest_eq : dot3 c (weightedSum3 ws (T.map Prod.fst)) = sumInt ws * b := by
      rw [hp_eq] at hdot; omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hp_eq
    · exact tight_face_ge c b ws T hall.2 (fun y hy => hge y (List.mem_cons_of_mem _ hy)) hrest_eq x hmem
  | [], _ :: _, hall, _, _, _, _ => False.elim hall
  | _ :: _, [], hall, _, _, _, _ => False.elim hall

private theorem tight_face_le (c : Pt3) (b : Int) :
    ∀ (ws : List Int) (T : List (Pt3 × Int)),
      All₂ (fun wi _ => 0 < wi) ws T →
      (∀ x ∈ T, dot3 c x.1 ≤ b) →
      dot3 c (weightedSum3 ws (T.map Prod.fst)) = sumInt ws * b →
      ∀ x ∈ T, dot3 c x.1 = b := by
  intro ws T hall hle heq x hx
  have hneg : ∀ p : Pt3, dot3 (smul3 (-1) c) p = -dot3 c p := fun p => by
    simp only [smul3, dot3]; grind
  have hge := tight_face_ge (smul3 (-1) c) (-b) ws T hall
    (fun y hy => by have := hle y hy; rw [hneg]; omega)
    (by
      rw [hneg]
      have h2 : sumInt ws * (-b) = -(sumInt ws * b) := Int.mul_neg _ _
      omega) x hx
  rw [hneg] at hge
  omega

private theorem even_aff_inv (c : Pt3) :
    ∀ (a : List Int) (ps : List Pt3),
      a.length = ps.length →
      (∀ p ∈ ps, 2 ∣ dot3 c p) →
      2 ∣ dot3 c (weightedSum3 a ps)
  | [], [], _, _ => by simp [weightedSum3, dot3]
  | ai :: as, p :: ps, hlen, hev => by
    have h0 : 2 ∣ dot3 c p := hev p (List.mem_cons_self ..)
    have ih := even_aff_inv c as ps (by simp at hlen; omega) (fun q hq => hev q (List.mem_cons_of_mem p hq))
    simp only [weightedSum3]
    have hdot : dot3 c (add3 (smul3 ai p) (weightedSum3 as ps)) =
        ai * dot3 c p + dot3 c (weightedSum3 as ps) := by
      simp only [add3, smul3, dot3]; grind
    rw [hdot]
    rcases h0 with ⟨k0, hk0⟩
    rcases ih with ⟨k1, hk1⟩
    exact ⟨ai * k0 + k1, by grind⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private theorem all2_pos_of_bounds (M : Int) :
    ∀ {ws : List Int} {T : List (Pt3 × Int)},
      All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) ws T → All₂ (fun wi _ => 0 < wi) ws T
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.1, all2_pos_of_bounds M h.2⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem sublist_nodup {α : Type} :
    ∀ {l1 l2 : List α}, l1.Sublist l2 → l2.Nodup → l1.Nodup
  | _, _, List.Sublist.slnil, _ => List.nodup_nil
  | _, _, List.Sublist.cons _ hsub, hnd => sublist_nodup hsub (List.nodup_cons.mp hnd).2
  | _, _, List.Sublist.cons_cons a hsub, hnd => by
    have h' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, sublist_nodup hsub h'.2⟩
    intro hm
    exact h'.1 (hsub.subset hm)

private theorem no_singleton_cap_le (denom M : Int) (T : List (Pt3 × Int)) (w : List Int)
    (hM : M > 0) (hnd : T.Nodup) (hne : T ≠ [])
    (hall : All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) w T)
    (hsum : sumInt w = M * denom)
    (p0 : Pt3) (c0 : Int) (hc0 : c0 ≤ denom)
    (honly : ∀ x ∈ T, x = (p0, c0)) : False := by
  match T, w with
  | [], _ => exact hne rfl
  | [x], [w0] =>
    have hx : x = (p0, c0) := honly x (List.mem_cons_self ..)
    subst hx
    simp only [All₂, sumInt] at hall hsum
    have hmul : M * c0 ≤ M * denom := Int.mul_le_mul_of_nonneg_left hc0 (by omega)
    omega
  | x1 :: x2 :: _, _ =>
    have h1 := honly x1 (List.mem_cons_self ..)
    have h2 := honly x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hnd' := List.nodup_cons.mp hnd
    apply hnd'.1
    rw [h1, ← h2]
    exact List.mem_cons_self ..
  | [_], [] => exact False.elim hall
  | [_], _ :: _ :: _ => exact False.elim hall.2

/-! ### Certificate (1): Refutation of the 2-Point Deleted-Pile Strict-Witness Claim -/

theorem deleted_pile_two_point_no_witness :
    ¬ HasStrictWitness [((1, 0, -1), 100), ((1, 0, 3), 99)] 100 := by
  rintro ⟨_, T, hsub, hne, _, M, hM, w, u, a, hall, halen, hsumw, hbar, hsuma, haff⟩
  have hT_nd : T.Nodup := sublist_nodup hsub (by decide)
  have hT_sub : ∀ x ∈ T, x = ((1, 0, -1), 100) ∨ x = ((1, 0, 3), 99) := by
    intro x hx
    have hm := hsub.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  match T, w, a with
  | [], _, _ => exact hne rfl
  | [x], [w0], _ =>
    rcases hT_sub x (List.mem_cons_self ..) with rfl | rfl
    · simp only [All₂, sumInt] at hall hsumw; omega
    · simp only [All₂, sumInt] at hall hsumw; omega
  | [x1, x2], [w0, w1], [a0, a1] =>
    have hnd' := List.nodup_cons.mp hT_nd
    have h12 : (x1 = ((1, 0, -1), 100) ∧ x2 = ((1, 0, 3), 99)) ∨
               (x1 = ((1, 0, 3), 99) ∧ x2 = ((1, 0, -1), 100)) := by
      rcases hT_sub x1 (List.mem_cons_self ..) with h1 | h1 <;>
        rcases hT_sub x2 (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h2 | h2
      · exfalso; apply hnd'.1; rw [h1, ← h2]; exact List.mem_cons_self ..
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; apply hnd'.1; rw [h1, ← h2]; exact List.mem_cons_self ..
    rcases u with ⟨ux, uy, uz⟩
    rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [All₂, List.map, weightedSum3, add3, smul3, sumInt, Prod.mk.injEq] at hall hsumw hbar hsuma haff
      have hz_lo : -(M * 100) < M * 100 * uz := by omega
      have hz_hi : M * 100 * uz < 3 * (M * 100) := by omega
      have hu_lo : -1 < uz := by
        by_cases h : uz ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 100 by omega); omega
        · omega
      have hu_hi : uz < 3 := by
        by_cases h : uz ≥ 3
        · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 100 by omega); omega
        · omega
      omega
    · simp only [All₂, List.map, weightedSum3, add3, smul3, sumInt, Prod.mk.injEq] at hall hsumw hbar hsuma haff
      have hz_lo : -(M * 100) < M * 100 * uz := by omega
      have hz_hi : M * 100 * uz < 3 * (M * 100) := by omega
      have hu_lo : -1 < uz := by
        by_cases h : uz ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 100 by omega); omega
        · omega
      have hu_hi : uz < 3 := by
        by_cases h : uz ≥ 3
        · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 100 by omega); omega
        · omega
      omega
  | x1 :: x2 :: x3 :: _, _, _ =>
    have hle := hsub.length_le
    simp at hle
  | [_], [], _ => exact False.elim hall
  | [_], _ :: _ :: _, _ => exact False.elim hall.2
  | [_, _], [], _ => exact False.elim hall
  | [_, _], [_], _ => exact False.elim hall.2
  | [_, _], _ :: _ :: _ :: _, _ => exact False.elim hall.2.2
  | [_, _], [_, _], [] => simp at halen
  | [_, _], [_, _], [_] => simp at halen
  | [_, _], [_, _], _ :: _ :: _ :: _ => simp at halen

/-! ### Certificate (2): Full-Prism Height Noise `99/100` Witness -/

def heightNoise99Table : List (Pt3 × Int) :=
  (stdPrism.filter (fun p => p != (1, 0, 1))).map (fun p => (p, (100 : Int))) ++ [((1, 0, 3), 99)]

def heightNoise99Cert : StrictWitnessCert :=
  { idxs := [0, 1, 3, 8], M := 3, w := [50, 50, 75, 125], u := (1, 0, 1), a := [1, 1, -1, 0] }

theorem height_noise_99_100_has_witness : HasStrictWitness heightNoise99Table 100 :=
  checkStrictWitness_sound heightNoise99Table 100 heightNoise99Cert (by decide)

/-! ### Certificate (3): Tiny Height Noise `1/1000` Non-Witness -/

def tinyHeightNoiseTable : List (Pt3 × Int) :=
  (stdPrism.filter (fun p => p != (1, 0, 1))).map (fun p => (p, (1000 : Int))) ++ [((1, 0, 3), 1)]

private theorem tinyHeightNoiseTable_eq :
    tinyHeightNoiseTable =
      [((0, 0, 0), 1000), ((2, 0, 0), 1000), ((0, 2, 0), 1000),
       ((1, 0, -1), 1000), ((0, 1, -1), 1000), ((0, 1, 1), 1000),
       ((1, 1, -1), 1000), ((1, 1, 1), 1000), ((1, 0, 3), 1)] := by decide

private theorem tiny_z_upper_on_y0 (M : Int) (hM : M > 0) :
    ∀ (ws : List Int) (T : List (Pt3 × Int)),
      T.Nodup →
      All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) ws T →
      (∀ x ∈ T, x ∈ tinyHeightNoiseTable ∧ x.1.2.1 = 0) →
      (weightedSum3 ws (T.map Prod.fst)).2.2 < 3 * M := by
  intro ws T hnd hall hmem
  have haux : ∀ (ws : List Int) (T : List (Pt3 × Int)),
      T.Nodup →
      All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) ws T →
      (∀ x ∈ T, x ∈ tinyHeightNoiseTable ∧ x.1.2.1 = 0) →
      (weightedSum3 ws (T.map Prod.fst)).2.2 ≤ if ((1, 0, 3), 1) ∈ T then 3 * M - 3 else 0 := by
    intro ws T
    induction T generalizing ws with
    | nil =>
      intro _ hall _
      cases ws with
      | nil => simp [weightedSum3]
      | cons _ _ => exact False.elim hall
    | cons x tl ih =>
      intro hnd hall hmem
      cases ws with
      | nil => exact False.elim hall
      | cons w ws =>
        have hnd' := List.nodup_cons.mp hnd
        have ih' := ih ws hnd'.2 hall.2 (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        have hx := hmem x (List.mem_cons_self ..)
        have hx_cases : x = ((0, 0, 0), 1000) ∨ x = ((2, 0, 0), 1000) ∨
            x = ((1, 0, -1), 1000) ∨ x = ((1, 0, 3), 1) := by
          rcases hx with ⟨hm, hy0⟩
          rw [tinyHeightNoiseTable_eq] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
              (simp at hy0)
        simp only [List.map, weightedSum3, add3, smul3]
        have hmem_iff : ∀ a : Pt3 × Int, a ≠ ((1, 0, 3), 1) →
            (((1, 0, 3), 1) ∈ a :: tl ↔ ((1, 0, 3), 1) ∈ tl) := by
          intro a hne; simp [List.mem_cons, Ne.symm hne]
        rcases hx_cases with rfl | rfl | rfl | rfl
        · simp only [hmem_iff ((0, 0, 0), 1000) (by decide)]
          by_cases hc : ((1, 0, 3), 1) ∈ tl <;> simp only [hc, ↓reduceIte] at ih' ⊢ <;> omega
        · simp only [hmem_iff ((2, 0, 0), 1000) (by decide)]
          by_cases hc : ((1, 0, 3), 1) ∈ tl <;> simp only [hc, ↓reduceIte] at ih' ⊢ <;> omega
        · have hw0 : w > 0 := hall.1.1
          simp only [hmem_iff ((1, 0, -1), 1000) (by decide)]
          by_cases hc : ((1, 0, 3), 1) ∈ tl <;> simp only [hc, ↓reduceIte] at ih' ⊢ <;> omega
        · have hnotin : ((1, 0, 3), 1) ∉ tl := hnd'.1
          simp only [hnotin, ↓reduceIte] at ih'
          have hmem_head : ((1, 0, 3), 1) ∈ ((1, 0, 3), 1) :: tl := List.mem_cons_self ..
          simp only [hmem_head, ↓reduceIte]
          have hw_lt : w < M * 1 := hall.1.2
          omega
  have h := haux ws T hnd hall hmem
  split at h <;> omega

theorem tiny_height_noise_no_witness : ¬ HasStrictWitness tinyHeightNoiseTable 1000 := by
  rintro ⟨_, T, hsub, hne, _, M, hM, w, u, a, hall, halen, hsumw, hbar, hsuma, haff⟩
  have hT_nd : T.Nodup := sublist_nodup hsub (by decide)
  have hpos := all2_pos_of_bounds M hall
  have hT_mem : ∀ x ∈ T, x ∈ tinyHeightNoiseTable := fun x hx => hsub.subset hx
  have hT_cases : ∀ x ∈ T,
      x = ((0, 0, 0), 1000) ∨ x = ((2, 0, 0), 1000) ∨ x = ((0, 2, 0), 1000) ∨
      x = ((1, 0, -1), 1000) ∨ x = ((0, 1, -1), 1000) ∨ x = ((0, 1, 1), 1000) ∨
      x = ((1, 1, -1), 1000) ∨ x = ((1, 1, 1), 1000) ∨ x = ((1, 0, 3), 1) := by
    intro x hx
    have hm := hT_mem x hx
    rw [tinyHeightNoiseTable_eq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  have hMD : M * 1000 > 0 := by omega
  -- Base bounds: 0 ≤ u.1, 0 ≤ u.2.1, u.1 + u.2.1 ≤ 2
  have hx_ge : 0 ≤ u.1 := by
    have h := lin_bound_ge (1, 0, 0) 0 w T hpos (fun x hx => by
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dot3])
    rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
    by_cases hlt : u.1 < 0
    · have := Int.mul_neg_of_pos_of_neg hMD hlt; omega
    · omega
  have hy_ge : 0 ≤ u.2.1 := by
    have h := lin_bound_ge (0, 1, 0) 0 w T hpos (fun x hx => by
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dot3])
    rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
    by_cases hlt : u.2.1 < 0
    · have := Int.mul_neg_of_pos_of_neg hMD hlt; omega
    · omega
  have hxy_le : u.1 + u.2.1 ≤ 2 := by
    have h := lin_bound_le (1, 1, 0) 2 w T hpos (fun x hx => by
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dot3])
    rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
    have hfac : M * 1000 * u.1 + M * 1000 * u.2.1 = M * 1000 * (u.1 + u.2.1) := by grind
    by_cases hgt : u.1 + u.2.1 > 2
    · have := Int.mul_lt_mul_of_pos_left hgt hMD; omega
    · omega
  have hbase : (u.1 = 0 ∧ u.2.1 = 0) ∨ (u.1 = 2 ∧ u.2.1 = 0) ∨ (u.1 = 0 ∧ u.2.1 = 2) ∨
      (u.1 = 0 ∧ u.2.1 = 1) ∨ (u.1 = 1 ∧ u.2.1 = 1) ∨ (u.1 = 1 ∧ u.2.1 = 0) := by omega
  rcases hbase with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
  · -- Corner (0, 0)
    have ht := tight_face_ge (1, 1, 0) 0 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu1, hu2]; omega)
    exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (0, 0, 0) 1000 (by omega)
      (fun x hx => by
        have htx := ht x hx
        rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (simp [dot3] at htx))
  · -- Corner (2, 0)
    have ht := tight_face_le (1, 0, 0) 2 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu1]; omega)
    exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (2, 0, 0) 1000 (by omega)
      (fun x hx => by
        have htx := ht x hx
        rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (simp [dot3] at htx))
  · -- Corner (0, 2)
    have ht := tight_face_le (0, 1, 0) 2 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu2]; omega)
    exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (0, 2, 0) 1000 (by omega)
      (fun x hx => by
        have htx := ht x hx
        rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (simp [dot3] at htx))
  · -- Midpoint (0, 1): on face x = 0
    have htx := tight_face_ge (1, 0, 0) 0 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu1]; omega)
    have hsub_x0 : ∀ x ∈ T,
        x = ((0, 0, 0), 1000) ∨ x = ((0, 2, 0), 1000) ∨
        x = ((0, 1, -1), 1000) ∨ x = ((0, 1, 1), 1000) := by
      intro x hx
      have h0 := htx x hx
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
          (simp [dot3] at h0)
    have hz_ge : -1 ≤ u.2.2 := by
      have h := lin_bound_ge (0, 0, 1) (-1) w T hpos (fun x hx => by
        rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
      by_cases hlt : u.2.2 < -1
      · have := Int.mul_lt_mul_of_pos_left hlt hMD; omega
      · omega
    have hz_le : u.2.2 ≤ 1 := by
      have h := lin_bound_le (0, 0, 1) 1 w T hpos (fun x hx => by
        rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
      by_cases hgt : u.2.2 > 1
      · have := Int.mul_lt_mul_of_pos_left hgt hMD; omega
      · omega
    have hz_cases : u.2.2 = -1 ∨ u.2.2 = 0 ∨ u.2.2 = 1 := by omega
    rcases hz_cases with huz | huz | huz
    · have ht := tight_face_ge (0, 0, 1) (-1) w T hpos
        (fun x hx => by rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
        (by rw [hbar, hsumw]; simp only [smul3, dot3, huz]; omega)
      exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (0, 1, -1) 1000 (by omega)
        (fun x hx => by
          have h0 := ht x hx
          rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> first | rfl | (simp [dot3] at h0))
    · have hev := even_aff_inv (1, 1, 1) a (T.map Prod.fst) (by simp [halen]) (fun p hp => by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [haff] at hev
      simp only [dot3, hu1, hu2, huz] at hev
      rcases hev with ⟨k, hk⟩; omega
    · have ht := tight_face_le (0, 0, 1) 1 w T hpos
        (fun x hx => by rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
        (by rw [hbar, hsumw]; simp only [smul3, dot3, huz]; omega)
      exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (0, 1, 1) 1000 (by omega)
        (fun x hx => by
          have h0 := ht x hx
          rcases hsub_x0 x hx with rfl | rfl | rfl | rfl <;> first | rfl | (simp [dot3] at h0))
  · -- Midpoint (1, 1): on face x + y = 2
    have htxy := tight_face_le (1, 1, 0) 2 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu1, hu2]; omega)
    have hsub_xy2 : ∀ x ∈ T,
        x = ((2, 0, 0), 1000) ∨ x = ((0, 2, 0), 1000) ∨
        x = ((1, 1, -1), 1000) ∨ x = ((1, 1, 1), 1000) := by
      intro x hx
      have h0 := htxy x hx
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
          (simp [dot3] at h0)
    have hz_ge : -1 ≤ u.2.2 := by
      have h := lin_bound_ge (0, 0, 1) (-1) w T hpos (fun x hx => by
        rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
      by_cases hlt : u.2.2 < -1
      · have := Int.mul_lt_mul_of_pos_left hlt hMD; omega
      · omega
    have hz_le : u.2.2 ≤ 1 := by
      have h := lin_bound_le (0, 0, 1) 1 w T hpos (fun x hx => by
        rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
      by_cases hgt : u.2.2 > 1
      · have := Int.mul_lt_mul_of_pos_left hgt hMD; omega
      · omega
    have hz_cases : u.2.2 = -1 ∨ u.2.2 = 0 ∨ u.2.2 = 1 := by omega
    rcases hz_cases with huz | huz | huz
    · have ht := tight_face_ge (0, 0, 1) (-1) w T hpos
        (fun x hx => by rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
        (by rw [hbar, hsumw]; simp only [smul3, dot3, huz]; omega)
      exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (1, 1, -1) 1000 (by omega)
        (fun x hx => by
          have h0 := ht x hx
          rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> first | rfl | (simp [dot3] at h0))
    · have hev := even_aff_inv (1, 0, 1) a (T.map Prod.fst) (by simp [halen]) (fun p hp => by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [haff] at hev
      simp only [dot3, hu1, huz] at hev
      rcases hev with ⟨k, hk⟩; omega
    · have ht := tight_face_le (0, 0, 1) 1 w T hpos
        (fun x hx => by rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
        (by rw [hbar, hsumw]; simp only [smul3, dot3, huz]; omega)
      exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (1, 1, 1) 1000 (by omega)
        (fun x hx => by
          have h0 := ht x hx
          rcases hsub_xy2 x hx with rfl | rfl | rfl | rfl <;> first | rfl | (simp [dot3] at h0))
  · -- Midpoint (1, 0): on face y = 0, with z < 3/1000 < 1
    have hty := tight_face_ge (0, 1, 0) 0 w T hpos
      (fun x hx => by rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dot3])
      (by rw [hbar, hsumw]; simp only [smul3, dot3, hu2]; omega)
    have hsub_y0 : ∀ x ∈ T,
        x = ((0, 0, 0), 1000) ∨ x = ((2, 0, 0), 1000) ∨
        x = ((1, 0, -1), 1000) ∨ x = ((1, 0, 3), 1) := by
      intro x hx
      have h0 := hty x hx
      rcases hT_cases x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) |
          (simp [dot3] at h0)
    have hz_ge : -1 ≤ u.2.2 := by
      have h := lin_bound_ge (0, 0, 1) (-1) w T hpos (fun x hx => by
        rcases hsub_y0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [hbar, hsumw] at h; simp only [smul3, dot3] at h
      by_cases hlt : u.2.2 < -1
      · have := Int.mul_lt_mul_of_pos_left hlt hMD; omega
      · omega
    have hz_lt1 : u.2.2 < 1 := by
      have hup := tiny_z_upper_on_y0 M hM w T hT_nd hall (fun x hx => ⟨hT_mem x hx, by
        have h0 := hty x hx; simp [dot3] at h0; exact h0⟩)
      rw [hbar] at hup
      simp only [smul3] at hup
      by_cases hge1 : u.2.2 ≥ 1
      · have := Int.mul_le_mul_of_nonneg_left hge1 (show (0 : Int) ≤ M * 1000 by omega); omega
      · omega
    have hz_cases : u.2.2 = -1 ∨ u.2.2 = 0 := by omega
    rcases hz_cases with huz | huz
    · have ht := tight_face_ge (0, 0, 1) (-1) w T hpos
        (fun x hx => by rcases hsub_y0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
        (by rw [hbar, hsumw]; simp only [smul3, dot3, huz]; omega)
      exact no_singleton_cap_le 1000 M T w hM hT_nd hne hall hsumw (1, 0, -1) 1000 (by omega)
        (fun x hx => by
          have h0 := ht x hx
          rcases hsub_y0 x hx with rfl | rfl | rfl | rfl <;> first | rfl | (simp [dot3] at h0))
    · have hev := even_aff_inv (1, 0, 1) a (T.map Prod.fst) (by simp [halen]) (fun p hp => by
        rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        rcases hsub_y0 x hx with rfl | rfl | rfl | rfl <;> simp [dot3])
      rw [haff] at hev
      simp only [dot3, hu1, huz] at hev
      rcases hev with ⟨k, hk⟩; omega

/-! ### Certificate (4): All 27 Half-Weight Absorption Witnesses -/

def halfWeight27Certs : List StrictWitnessCert :=
  [ { idxs := [0, 1, 9], M := 1, w := [40, 20, 40], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [3, 4, 7, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 5, 8, 9], M := 1, w := [25, 25, 25, 25], u := (1, 1, 1), a := [0, 0, 1, 0] },
    { idxs := [0, 1, 9], M := 3, w := [150, 50, 100], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [3, 4, 7, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 5, 8, 9], M := 1, w := [25, 25, 25, 25], u := (1, 1, 1), a := [0, 0, 1, 0] },
    { idxs := [0, 1, 9], M := 3, w := [150, 50, 100], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [3, 4, 7, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 5, 8, 9], M := 1, w := [25, 25, 25, 25], u := (1, 1, 1), a := [0, 0, 1, 0] },
    { idxs := [0, 1, 9], M := 1, w := [40, 20, 40], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [0, 1, 5, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 1, w := [20, 20, 20, 20, 20], u := (1, 1, 1), a := [2, 2, 5, -7, -1] },
    { idxs := [0, 1, 9], M := 3, w := [150, 50, 100], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [0, 1, 5, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 1, w := [20, 20, 20, 20, 20], u := (1, 1, 1), a := [2, 2, 5, -7, -1] },
    { idxs := [0, 1, 9], M := 3, w := [150, 50, 100], u := (0, 0, 0), a := [1, 0, 0] },
    { idxs := [0, 1, 5, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 0), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 1, w := [20, 20, 20, 20, 20], u := (1, 1, 1), a := [2, 2, 5, -7, -1] },
    { idxs := [0, 1, 3, 9], M := 9, w := [400, 100, 100, 300], u := (0, 0, 0), a := [1, 0, 0, 0] },
    { idxs := [0, 1, 6, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 1), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 2, w := [50, 25, 25, 50, 50], u := (1, 1, 1), a := [-1, 2, 2, -1, -1] },
    { idxs := [0, 1, 3, 9], M := 9, w := [400, 100, 100, 300], u := (0, 0, 0), a := [1, 0, 0, 0] },
    { idxs := [0, 1, 6, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 1), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 2, w := [50, 25, 25, 50, 50], u := (1, 1, 1), a := [-1, 2, 2, -1, -1] },
    { idxs := [0, 1, 3, 9], M := 9, w := [400, 100, 100, 300], u := (0, 0, 0), a := [1, 0, 0, 0] },
    { idxs := [0, 1, 6, 9], M := 2, w := [25, 75, 50, 50], u := (1, 0, 1), a := [2, 1, -1, -1] },
    { idxs := [0, 1, 2, 5, 9], M := 2, w := [50, 25, 25, 50, 50], u := (1, 1, 1), a := [-1, 2, 2, -1, -1] } ]

def checkAll27HalfWeight : Bool :=
  (halfWeight27Tables.length == halfWeight27Certs.length) &&
  (halfWeight27Tables.zip halfWeight27Certs).all (fun (tab, cert) => checkStrictWitness tab 100 cert)

private theorem mem_zip_left_ex {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, hx => by cases hx
  | a :: xs, b :: ys, hlen, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨b, List.mem_cons_self ..⟩
    · rcases mem_zip_left_ex xs ys (by simp at hlen; omega) x hmem with ⟨y, hy⟩
      exact ⟨y, List.mem_cons_of_mem _ hy⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

theorem half_weight_27_instances_have_witness :
    ∀ tab ∈ halfWeight27Tables, HasStrictWitness tab 100 := by
  have hck : checkAll27HalfWeight = true := by decide
  simp only [checkAll27HalfWeight, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  intro tab htab
  rcases mem_zip_left_ex halfWeight27Tables halfWeight27Certs hck.1 tab htab with ⟨cert, hmem⟩
  exact checkStrictWitness_sound tab 100 cert (hck.2 (tab, cert) hmem)

/-! ### Certificate (5): Disjoint-Cap Partial-Replacement Counterexample -/

def partialRepBeforeTable : List (Pt3 × Int) :=
  [((-1, 2, 0), 12), ((0, 1, 0), 1), ((2, -1, 0), 8), ((2, 0, 0), 1), ((2, 0, 1), 1)]

theorem partial_replacement_before_no_witness :
    ¬ HasStrictWitness partialRepBeforeTable 20 := by
  rintro ⟨_, T, hsub, _, _, M, hM, w, u, _, hall, _, hsumw, hbar, _, _⟩
  -- Embed T's weights directly into the 5-slot table by padding missing slots with 0
  have hpad : ∀ (T L : List (Pt3 × Int)) (ws : List Int),
      T.Sublist L → (∀ x ∈ L, x.2 ≥ 0) →
      All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) ws T →
      ∃ vs : List Int,
        All₂ (fun vi tc => 0 ≤ vi ∧ vi ≤ M * tc.2) vs L ∧
        sumInt vs = sumInt ws ∧
        weightedSum3 vs (L.map Prod.fst) = weightedSum3 ws (T.map Prod.fst) := by
    intro T L ws hsub
    induction hsub generalizing ws with
    | slnil =>
      intro _ hall
      cases ws with
      | nil => exact ⟨[], trivial, rfl, rfl⟩
      | cons _ _ => exact False.elim hall
    | cons a hsub ih =>
      intro hL hall
      have ha0 : a.2 ≥ 0 := hL a (List.mem_cons_self ..)
      rcases ih ws (fun x hx => hL x (List.mem_cons_of_mem a hx)) hall with ⟨vs, hall_v, hsum_v, hws_v⟩
      exact ⟨0 :: vs, ⟨⟨by omega, Int.mul_nonneg (by omega) ha0⟩, hall_v⟩,
        by simp [sumInt, hsum_v],
        by simp only [List.map, weightedSum3, smul3, add3, Int.zero_mul, Int.zero_add, hws_v]⟩
    | cons_cons a hsub ih =>
      intro hL hall
      cases ws with
      | nil => exact False.elim hall
      | cons w ws =>
        rcases ih ws (fun x hx => hL x (List.mem_cons_of_mem a hx)) hall.2 with ⟨vs, hall_v, hsum_v, hws_v⟩
        exact ⟨w :: vs, ⟨⟨by have := hall.1.1; omega, by have := hall.1.2; omega⟩, hall_v⟩,
          by simp [sumInt, hsum_v], by simp only [List.map, weightedSum3, hws_v]⟩
  rcases hpad T partialRepBeforeTable w hsub (by
    intro x hx
    simp only [partialRepBeforeTable, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega) hall with ⟨vs, hvs, hsumv, hwsv⟩
  rcases vs with _ | ⟨v0, vs⟩; · exact False.elim hvs
  rcases vs with _ | ⟨v1, vs⟩; · exact False.elim hvs.2
  rcases vs with _ | ⟨v2, vs⟩; · exact False.elim hvs.2.2
  rcases vs with _ | ⟨v3, vs⟩; · exact False.elim hvs.2.2.2
  rcases vs with _ | ⟨v4, vs⟩; · exact False.elim hvs.2.2.2.2
  rcases vs with _ | ⟨_, _⟩
  · rcases hvs with ⟨hv0, hv1, hv2, hv3, hv4, _⟩
    rw [hbar] at hwsv
    simp only [partialRepBeforeTable, List.map, weightedSum3, add3, smul3, sumInt, Prod.mk.injEq] at hwsv hsumv
    have hM20 : M * 20 > 0 := by omega
    have hu1_pos : M * 20 * u.1 > 0 := by omega
    have hu2_pos : M * 20 * u.2.1 > 0 := by omega
    have hu12_lt : M * 20 * (u.1 + u.2.1) < 2 * (M * 20) := by
      have : M * 20 * (u.1 + u.2.1) = M * 20 * u.1 + M * 20 * u.2.1 := Int.mul_add _ _ _
      omega
    have hu1 : u.1 ≥ 1 := by
      by_cases h : u.1 ≤ 0
      · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 20 by omega); omega
      · omega
    have hu2 : u.2.1 ≥ 1 := by
      by_cases h : u.2.1 ≤ 0
      · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 20 by omega); omega
      · omega
    have hu12 : u.1 + u.2.1 < 2 := by
      by_cases h : u.1 + u.2.1 ≥ 2
      · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ M * 20 by omega); omega
      · omega
    omega
  · exact False.elim hvs.2.2.2.2.2

def partialRepAfterTable : List (Pt3 × Int) :=
  [((-1, 2, 0), 12), ((0, 1, 0), 1), ((1, 0, 0), 20)]

def partialRepAfterCert : StrictWitnessCert :=
  { idxs := [0, 1, 2], M := 5, w := [49, 2, 49], u := (0, 1, 0), a := [0, 1, 0] }

theorem partial_replacement_after_has_witness : HasStrictWitness partialRepAfterTable 20 :=
  checkStrictWitness_sound partialRepAfterTable 20 partialRepAfterCert (by decide)

/-- Complete exact lattice witness and counterexample certificate suite (Section 4.1 & Section 5.4). -/
theorem lattice_certificates : LatticeCertificatesStatement :=
  ⟨deleted_pile_two_point_no_witness,
   height_noise_99_100_has_witness,
   tiny_height_noise_no_witness,
   half_weight_27_instances_have_witness,
   partial_replacement_before_no_witness,
   partial_replacement_after_has_witness⟩

/-! ## Section 3: Local Stability Core (Section 2), Deficit Absorption (Lemma 2.2) & Lower Bound (Section 7) -/

private theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map, sumNat]; omega

private theorem sumNat_map_zero {α : Type} (l : List α) :
    sumNat (l.map (fun _ => 0)) = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp only [List.map, sumNat]; omega

private theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a tl ih =>
    simp only [List.map, sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sumNat_fin9_ite (a0 : Fin 9) (c : Nat) :
    sumNat ((List.finRange 9).map (fun a => if a0 = a then c else 0)) = c := by
  rcases a0 with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ =>
    simp [List.finRange, sumNat]

private theorem sumNat_fin_ite {n : Nat} (j0 : Fin n) (c : Nat) :
    ∀ l : List (Fin n), l.Nodup → j0 ∈ l →
      sumNat (l.map (fun j => if j = j0 then c else 0)) = c
  | [], _, hm => by cases hm
  | a :: tl, hnd, hm => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map, sumNat]
    by_cases haj : a = j0
    · subst haj
      have h0 : sumNat (tl.map (fun j => if j = a then c else 0)) = 0 := by
        have : ∀ l : List (Fin n), a ∉ l → sumNat (l.map (fun j => if j = a then c else 0)) = 0 := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons b bs ih2 =>
            intro hna
            have hne : b ≠ a := fun h => hna (h ▸ List.mem_cons_self ..)
            simp only [List.map, sumNat, hne, ↓reduceIte]
            have := ih2 (fun h => hna (List.mem_cons_of_mem b h))
            omega
        exact this tl hnd'.1
      simp [h0]
    · have hmem : j0 ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm haj)
      simp only [haj, ↓reduceIte]
      have ih := sumNat_fin_ite j0 c tl hnd'.2 hmem
      omega

private theorem sumNat_filter_count {m : Nat} (assign : Fin m → Fin 9) :
    ∀ js : List (Fin m),
      sumNat ((List.finRange 9).map (fun a => (js.filter (fun j => decide (assign j = a))).length)) =
        js.length
  | [] => by simp [List.finRange, sumNat]
  | j :: js => by
    have ih := sumNat_filter_count assign js
    have hstep : (List.finRange 9).map (fun a => ((j :: js).filter (fun k => decide (assign k = a))).length) =
        (List.finRange 9).map (fun a =>
          (if assign j = a then 1 else 0) + (js.filter (fun k => decide (assign k = a))).length) := by
      apply List.map_congr_left
      intro a _
      simp only [List.filter_cons]
      by_cases h : assign j = a
      · simp [h]; omega
      · simp [h]
    rw [hstep, sumNat_map_add, sumNat_fin9_ite, ih]
    simp only [List.length_cons]; omega

private theorem pigeonhole_fin9 (f g : Fin 9 → Nat)
    (hgt : finSumNat f > finSumNat g) :
    ∃ x : Fin 9, f x > g x := by
  have haux : ∀ (l : List (Fin 9)), sumNat (l.map f) > sumNat (l.map g) → ∃ x ∈ l, f x > g x := by
    intro l
    induction l with
    | nil => intro h; simp [sumNat] at h
    | cons a tl ih =>
      intro h
      simp only [List.map, sumNat] at h
      by_cases ha : f a > g a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · rcases ih (by omega) with ⟨x, hx, hfx⟩
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
  rcases haux (List.finRange 9) hgt with ⟨x, _, hfx⟩
  exact ⟨x, hfx⟩

private theorem first_crossing_prefix {α : Type} (w : α → Nat) (d : Nat) :
    ∀ (l : List α),
      (∀ x ∈ l, 1 ≤ w x ∧ w x ≤ d) →
      sumNat (l.map w) ≥ d + 1 →
      ∃ pref : List α, pref.Sublist l ∧ pref ≠ [] ∧
        d + 1 ≤ sumNat (pref.map w) ∧ sumNat (pref.map w) ≤ 2 * d := by
  intro l
  induction l with
  | nil => intro _ h; simp [sumNat] at h
  | cons a tl ih =>
    intro hb hsum
    have ha := hb a (List.mem_cons_self ..)
    by_cases hrest : sumNat (tl.map w) ≥ d + 1
    · rcases ih (fun x hx => hb x (List.mem_cons_of_mem a hx)) hrest with ⟨pref, hsub, hne, hlo, hhi⟩
      exact ⟨pref, List.Sublist.cons a hsub, hne, hlo, hhi⟩
    · refine ⟨a :: tl, List.Sublist.refl _, by simp, hsum, ?_⟩
      simp only [List.map, sumNat]
      omega

private theorem finSumNat_ge_pair {x a : Fin 9} (hne : x ≠ a) (f : Fin 9 → Nat) :
    f x + f a ≤ finSumNat f := by
  have haux : ∀ (l : List (Fin 9)), l.Nodup → x ∈ l → a ∈ l → f x + f a ≤ sumNat (l.map f) := by
    intro l
    induction l with
    | nil => intro _ hx _; cases hx
    | cons b tl ih =>
      intro hnd hx ha
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map, sumNat]
      by_cases hbx : b = x
      · subst hbx
        have ham : a ∈ tl := (List.mem_cons.mp ha).resolve_left (Ne.symm hne)
        have hle : ∀ (u : List (Fin 9)), a ∈ u → f a ≤ sumNat (u.map f) := by
          intro u
          induction u with
          | nil => intro h; cases h
          | cons c cs ih2 =>
            intro hc
            simp only [List.map, sumNat]
            rcases List.mem_cons.mp hc with rfl | htl
            · omega
            · have := ih2 htl; omega
        have := hle tl ham; omega
      · by_cases hba : b = a
        · subst hba
          have hxm : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
          have hle : ∀ (u : List (Fin 9)), x ∈ u → f x ≤ sumNat (u.map f) := by
            intro u
            induction u with
            | nil => intro h; cases h
            | cons c cs ih2 =>
              intro hc
              simp only [List.map, sumNat]
              rcases List.mem_cons.mp hc with rfl | htl
              · omega
              · have := ih2 htl; omega
          have := hle tl hxm; omega
        · have hxm : x ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hbx)
          have ham : a ∈ tl := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
          have := ih hnd'.2 hxm ham; omega
  exact haux (List.finRange 9) (List.nodup_finRange 9) (List.mem_finRange x) (List.mem_finRange a)

private theorem finSumNat_ge_one {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    f a ≤ finSumNat f := by
  have hle : ∀ (u : List (Fin n)), a ∈ u → f a ≤ sumNat (u.map f) := by
    intro u
    induction u with
    | nil => intro h; cases h
    | cons c cs ih =>
      intro hc
      simp only [List.map, sumNat]
      rcases List.mem_cons.mp hc with rfl | htl
      · omega
      · have := ih htl; omega
  exact hle (List.finRange n) (List.mem_finRange a)

private theorem sumNat_le_sumNat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have h0 := h a (List.mem_cons_self ..)
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map, sumNat]; omega

private theorem weightedSum3_add {n : Nat} (f g : Fin n → Int) (X : Fin n → Pt3) :
    ∀ l : List (Fin n),
      weightedSum3 (l.map (fun i => f i + g i)) (l.map X) =
        add3 (weightedSum3 (l.map f) (l.map X)) (weightedSum3 (l.map g) (l.map X))
  | [] => by simp [weightedSum3, add3]
  | a :: tl => by
    have ih := weightedSum3_add f g X tl
    simp only [List.map, weightedSum3, add3, smul3, Prod.mk.injEq] at ih ⊢
    exact ⟨by grind, by grind, by grind⟩

private theorem weightedSum3_zero {n : Nat} (X : Fin n → Pt3) :
    ∀ l : List (Fin n), weightedSum3 (l.map (fun _ => (0 : Int))) (l.map X) = (0, 0, 0)
  | [] => rfl
  | a :: tl => by
    have ih := weightedSum3_zero X tl
    simp [weightedSum3, smul3, add3, ih]

private theorem weightedSum3_ite_single {n : Nat} (j0 : Fin n) (c : Int) (X : Fin n → Pt3) :
    ∀ l : List (Fin n), l.Nodup → j0 ∈ l →
      weightedSum3 (l.map (fun j => if j = j0 then c else 0)) (l.map X) = smul3 c (X j0)
  | [], _, hm => by cases hm
  | a :: tl, hnd, hm => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map, weightedSum3]
    by_cases haj : a = j0
    · subst haj
      have h0 : weightedSum3 (tl.map (fun j => if j = a then c else 0)) (tl.map X) = (0, 0, 0) := by
        have : ∀ u : List (Fin n), a ∉ u →
            weightedSum3 (u.map (fun j => if j = a then c else 0)) (u.map X) = (0, 0, 0) := by
          intro u
          induction u with
          | nil => intro _; rfl
          | cons b bs ih2 =>
            intro hna
            have hne : b ≠ a := fun h => hna (h ▸ List.mem_cons_self ..)
            simp only [List.map, weightedSum3, hne, ↓reduceIte]
            have := ih2 (fun h => hna (List.mem_cons_of_mem b h))
            simp [smul3, add3, this]
        exact this tl hnd'.1
      simp [h0, add3]
    · have hmem : j0 ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm haj)
      simp only [haj, ↓reduceIte]
      have ih := weightedSum3_ite_single j0 c X tl hnd'.2 hmem
      rw [ih]; simp [smul3, add3]

private theorem weightedSum3_sublist_indicator {n : Nat} (X : Fin n → Pt3) :
    ∀ (pref l : List (Fin n)), pref.Sublist l → l.Nodup →
      weightedSum3 (l.map (fun j => if pref.contains j then (1 : Int) else 0)) (l.map X) =
        weightedSum3 (pref.map (fun _ => (1 : Int))) (pref.map X) := by
  intro pref l hsub hnd
  induction hsub with
  | slnil => rfl
  | cons a hsub ih =>
    rename_i l1 l2
    have hnd' := List.nodup_cons.mp hnd
    have hna : a ∉ l1 := fun hm => hnd'.1 (hsub.subset hm)
    have hcf : l1.contains a = false := by
      cases hc : l1.contains a
      · rfl
      · exact False.elim (hna (by simpa [List.contains_eq_mem] using hc))
    simp only [List.map, weightedSum3, hcf, Bool.false_eq_true, ↓reduceIte, smul3, add3]
    rw [ih hnd'.2]
    simp
  | cons_cons a hsub ih =>
    rename_i l1 l2
    have hnd' := List.nodup_cons.mp hnd
    have hhead : ((a :: l1).contains a) = true := by simp [List.contains_eq_mem]
    have htail_eq : l2.map (fun j => if (a :: l1).contains j then (1 : Int) else 0) =
        l2.map (fun j => if l1.contains j then (1 : Int) else 0) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ a := fun h => hnd'.1 (h ▸ hj)
      have h1 : (a :: l1).contains j = l1.contains j := by
        simp [List.contains_eq_mem, hne]
      rw [h1]
    simp only [List.map, weightedSum3, hhead, ↓reduceIte]
    rw [htail_eq, ih hnd'.2]

private theorem sumNat_sublist_indicator {n : Nat} :
    ∀ (pref l : List (Fin n)), pref.Sublist l → l.Nodup →
      sumNat (l.map (fun j => if pref.contains j then 1 else 0)) = pref.length := by
  intro pref l hsub hnd
  induction hsub with
  | slnil => rfl
  | cons a hsub ih =>
    rename_i l1 l2
    have hnd' := List.nodup_cons.mp hnd
    have hna : a ∉ l1 := fun hm => hnd'.1 (hsub.subset hm)
    have hcf : l1.contains a = false := by
      cases hc : l1.contains a
      · rfl
      · exact False.elim (hna (by simpa [List.contains_eq_mem] using hc))
    simp only [List.map, sumNat, hcf, Bool.false_eq_true, ↓reduceIte]
    have := ih hnd'.2; omega
  | cons_cons a hsub ih =>
    rename_i l1 l2
    have hnd' := List.nodup_cons.mp hnd
    have hhead : ((a :: l1).contains a) = true := by simp [List.contains_eq_mem]
    have htail_eq : l2.map (fun j => if (a :: l1).contains j then 1 else 0) =
        l2.map (fun j => if l1.contains j then 1 else 0) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ a := fun h => hnd'.1 (h ▸ hj)
      have h1 : (a :: l1).contains j = l1.contains j := by simp [List.contains_eq_mem, hne]
      rw [h1]
    simp only [List.map, sumNat, List.length_cons, hhead, ↓reduceIte]
    rw [htail_eq, ih hnd'.2]; omega

private theorem cong3_zero (p : Nat) : Cong3 p (0, 0, 0) (0, 0, 0) := by
  exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩⟩

private theorem cong3_add (p : Nat) (a b : Pt3) (ha : Cong3 p a (0, 0, 0)) (hb : Cong3 p b (0, 0, 0)) :
    Cong3 p (add3 a b) (0, 0, 0) := by
  rcases ha with ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩⟩
  rcases hb with ⟨⟨l1, g1⟩, ⟨l2, g2⟩, ⟨l3, g3⟩⟩
  simp only [Cong3, add3] at *
  exact ⟨⟨k1 + l1, by grind⟩, ⟨k2 + l2, by grind⟩, ⟨k3 + l3, by grind⟩⟩

private theorem cong3_smul_p (p : Nat) (k : Int) (v : Pt3) :
    Cong3 p (smul3 (k * (p : Int)) v) (0, 0, 0) := by
  simp only [Cong3, smul3]
  exact ⟨⟨k * v.1, by grind⟩, ⟨k * v.2.1, by grind⟩, ⟨k * v.2.2, by grind⟩⟩

private theorem sum_certs_add3 {R : Nat} (X : Fin 9 → Pt3) (y : Fin R → Pt3) (c : Fin R → Fin 9 → Nat) :
    ∀ pref : List (Fin R),
      add3 (weightedSum3 (pref.map (fun _ => (1 : Int))) (pref.map y))
           (weightedSum3 ((List.finRange 9).map (fun a => (sumNat (pref.map (fun j => c j a)) : Int)))
                         ((List.finRange 9).map X)) =
      pref.foldr (fun j acc => add3 (add3 (y j) (finSum3 (c j) X)) acc) (0, 0, 0)
  | [] => by
    simp only [List.map, weightedSum3, sumNat, List.foldr]
    have hz := weightedSum3_zero X (List.finRange 9)
    change add3 (0, 0, 0) (weightedSum3 ((List.finRange 9).map (fun _ => (0 : Int))) ((List.finRange 9).map X)) = (0, 0, 0)
    rw [hz]; rfl
  | j :: tl => by
    have ih := sum_certs_add3 X y c tl
    simp only [List.map, weightedSum3, sumNat, List.foldr, finSum3] at ih ⊢
    have hsplit : (List.finRange 9).map (fun a => ((c j a + sumNat (tl.map (fun k => c k a)) : Nat) : Int)) =
        (List.finRange 9).map (fun a => (c j a : Int) + (sumNat (tl.map (fun k => c k a)) : Int)) := by
      apply List.map_congr_left; intro a _; omega
    rw [hsplit, weightedSum3_add]
    have hadd_assoc : ∀ A B C D : Pt3,
        add3 (add3 A B) (add3 C D) = add3 (add3 A C) (add3 B D) := by
      intro A B C D; simp only [add3, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
    rw [hadd_assoc, ih]
    have hone : smul3 1 (y j) = y j := by simp [smul3]
    rw [hone]

private theorem foldr_cong3 {R : Nat} (p : Nat) (f : Fin R → Pt3)
    (hf : ∀ j, Cong3 p (f j) (0, 0, 0)) :
    ∀ l : List (Fin R), Cong3 p (l.foldr (fun j acc => add3 (f j) acc) (0, 0, 0)) (0, 0, 0)
  | [] => cong3_zero p
  | j :: tl => cong3_add p (f j) _ (hf j) (foldr_cong3 p f hf tl)

/-- Full General Deficit Absorption Lemma (Lemma 2.2) for ALL `p ≥ 2` and `1 ≤ R ≤ (p + 1) / 2`. -/
theorem general_deficit_absorption_lemma :
    ∀ (p R : Nat) (X : Fin 9 → Pt3) (delta : Fin 9 → Nat) (y : Fin R → Pt3)
      (c : Fin R → Fin 9 → Nat),
    p ≥ 2 → R ≥ 1 → 2 * R ≤ p + 1 →
    finSumNat delta = R - 1 →
    (∀ j : Fin R, finSumNat (c j) = p - 1 ∧
      Cong3 p (add3 (y j) (finSum3 (c j) X)) (0, 0, 0)) →
    ∃ (u : Fin R → Nat) (m : Fin 9 → Nat),
      (∀ j : Fin R, u j ≤ 1) ∧
      finSumNat u ≥ 1 ∧
      (∀ a : Fin 9, m a ≤ p - 1 - delta a) ∧
      finSumNat u + finSumNat m = p ∧
      Cong3 p (add3 (finSum3 u y) (finSum3 m X)) (0, 0, 0) := by
  intro p R X delta y c hp hR h2R hdel hcerts
  by_cases hfit : ∃ j : Fin R, ∀ a : Fin 9, c j a ≤ p - 1 - delta a
  · -- Case 1: Some single outlier certificate already fits all core piles
    rcases hfit with ⟨j0, hj0⟩
    let u : Fin R → Nat := fun j => if j = j0 then 1 else 0
    refine ⟨u, c j0, ?_, ?_, hj0, ?_, ?_⟩
    · intro j; dsimp [u]; split <;> omega
    · have hu1 : finSumNat u = 1 :=
        sumNat_fin_ite j0 1 (List.finRange R) (List.nodup_finRange R) (List.mem_finRange j0)
      omega
    · have hu1 : finSumNat u = 1 :=
        sumNat_fin_ite j0 1 (List.finRange R) (List.nodup_finRange R) (List.mem_finRange j0)
      have hc1 := (hcerts j0).1
      omega
    · have hsum_u : finSum3 u y = y j0 := by
        unfold finSum3
        have hmap : (List.finRange R).map (fun j => (u j : Int)) =
            (List.finRange R).map (fun j => if j = j0 then (1 : Int) else 0) := by
          apply List.map_congr_left; intro j _; dsimp [u]; split <;> rfl
        rw [hmap, weightedSum3_ite_single j0 1 y (List.finRange R) (List.nodup_finRange R) (List.mem_finRange j0)]
        simp [smul3]
      rw [hsum_u]
      exact (hcerts j0).2
  · -- Case 2: Every outlier overloads some core pile; pigeonhole + first crossing prefix
    have hover : ∀ j : Fin R, ∃ a : Fin 9, c j a > p - 1 - delta a := by
      intro j
      by_cases hex : ∃ a : Fin 9, c j a > p - 1 - delta a
      · exact hex
      · exfalso; apply hfit; refine ⟨j, fun a => ?_⟩
        by_cases hgt : c j a > p - 1 - delta a
        · exact False.elim (hex ⟨a, hgt⟩)
        · omega
    -- Choose an overloaded pile `assign j : Fin 9` for each outlier `j`
    let assign (j : Fin R) : Fin 9 :=
      match (List.finRange 9).find? (fun a => decide (c j a > p - 1 - delta a)) with
      | some a => a
      | none => 0
    have hassign : ∀ j : Fin R, c j (assign j) > p - 1 - delta (assign j) := by
      intro j
      dsimp [assign]
      cases hfind : (List.finRange 9).find? (fun a => decide (c j a > p - 1 - delta a)) with
      | some a =>
        have := List.find?_some hfind
        simpa [decide_eq_true_eq] using this
      | none =>
        exfalso
        rcases hover j with ⟨a, ha⟩
        have hnone := List.find?_eq_none.mp hfind a (List.mem_finRange a)
        exact hnone (decide_eq_true ha)
    let cnt (a : Fin 9) : Nat := ((List.finRange R).filter (fun j => decide (assign j = a))).length
    have hcnt_sum : finSumNat cnt = R := by
      unfold finSumNat cnt
      rw [sumNat_filter_count assign (List.finRange R), List.length_finRange]
    rcases pigeonhole_fin9 cnt delta (by omega) with ⟨x, hx_gt⟩
    let js := (List.finRange R).filter (fun j => decide (assign j = x))
    have hjs_sub : js.Sublist (List.finRange R) := List.filter_sublist
    have hjs_len : js.length ≥ delta x + 1 := hx_gt
    let w (j : Fin R) : Nat := p - c j x
    have hw_bounds : ∀ j ∈ js, 1 ≤ w j ∧ w j ≤ delta x := by
      intro j hj
      have hax : assign j = x := by
        have := (List.mem_filter.mp hj).2
        simpa [decide_eq_true_eq] using this
      have hc_gt : c j x > p - 1 - delta x := hax ▸ hassign j
      have hc_le : c j x ≤ p - 1 := by
        have h1 := finSumNat_ge_one x (c j)
        have h2 := (hcerts j).1
        omega
      dsimp [w]; omega
    have hjs_wsum : sumNat (js.map w) ≥ delta x + 1 := by
      have h1 : sumNat (js.map (fun _ => 1)) ≤ sumNat (js.map w) :=
        sumNat_le_sumNat js (fun _ => 1) w (fun j hj => (hw_bounds j hj).1)
      rw [sumNat_map_const, Nat.mul_one] at h1
      omega
    rcases first_crossing_prefix w (delta x) js hw_bounds hjs_wsum with ⟨pref, hpref_js, hpref_ne, hW_lo, hW_hi⟩
    have hpref_sub : pref.Sublist (List.finRange R) := hpref_js.trans hjs_sub
    let W := sumNat (pref.map w)
    have hdx_le : delta x ≤ R - 1 := by
      have := finSumNat_ge_one x delta; omega
    have hW_lt_p : W ≤ p - 1 := by omega
    let u (j : Fin R) : Nat := if pref.contains j then 1 else 0
    let m (a : Fin 9) : Nat := if a = x then p - W else sumNat (pref.map (fun j => c j a))
    have hu_sum : finSumNat u = pref.length :=
      sumNat_sublist_indicator pref (List.finRange R) hpref_sub (List.nodup_finRange R)
    -- Key identity: `W + ∑_{j ∈ pref} c j x = pref.length * p`
    have hW_plus_cx : W + sumNat (pref.map (fun j => c j x)) = pref.length * p := by
      have hpair : ∀ l : List (Fin R), (∀ j ∈ l, c j x ≤ p) →
          sumNat (l.map (fun j => p - c j x)) + sumNat (l.map (fun j => c j x)) = l.length * p := by
        intro l
        induction l with
        | nil => intro _; simp [sumNat]
        | cons j tl ih =>
          intro hle
          have h0 := hle j (List.mem_cons_self ..)
          have h1 := ih (fun k hk => hle k (List.mem_cons_of_mem j hk))
          simp only [List.map, sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      exact hpair pref (fun j hj => by
        have h1 := finSumNat_ge_one x (c j); have h2 := (hcerts j).1; omega)
    -- Double-sum of `c j a` over `a : Fin 9` and `j ∈ pref`
    have hc_double : sumNat ((List.finRange 9).map (fun a => sumNat (pref.map (fun j => c j a)))) =
        pref.length * (p - 1) := by
      have haux : ∀ l : List (Fin R),
          sumNat ((List.finRange 9).map (fun a => sumNat (l.map (fun j => c j a)))) =
            sumNat (l.map (fun j => finSumNat (c j))) := by
        intro l
        induction l with
        | nil =>
          simp only [List.map, sumNat]
          exact sumNat_map_zero (List.finRange 9)
        | cons j tl ih =>
          have hsp : (List.finRange 9).map (fun a => sumNat ((j :: tl).map (fun k => c k a))) =
              (List.finRange 9).map (fun a => c j a + sumNat (tl.map (fun k => c k a))) := rfl
          rw [hsp, sumNat_map_add, ih]
          rfl
      rw [haux pref]
      have heq : pref.map (fun j => finSumNat (c j)) = pref.map (fun _ => p - 1) :=
        List.map_congr_left (fun j _ => (hcerts j).1)
      rw [heq, sumNat_map_const]
    -- Also `sumNat ((List.finRange 9).map m) + sumNat (pref.map (fun j => c j x)) = (p - W) + pref.length * (p - 1)`
    have hm_sum_id : finSumNat m + sumNat (pref.map (fun j => c j x)) =
        (p - W) + pref.length * (p - 1) := by
      have hdiff : ∀ (l : List (Fin 9)) (f : Fin 9 → Nat) (val : Nat),
          l.Nodup → x ∈ l →
          sumNat (l.map (fun a => if a = x then val else f a)) + f x = val + sumNat (l.map f) := by
        intro l f val
        induction l with
        | nil => intro _ hx; cases hx
        | cons b tl ih =>
          intro hnd hx
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.map, sumNat]
          by_cases hbx : b = x
          · subst hbx
            have heq : tl.map (fun a => if a = b then val else f a) = tl.map f := by
              apply List.map_congr_left
              intro a ha
              have hne : a ≠ b := fun h => hnd'.1 (h ▸ ha)
              simp only [hne, ↓reduceIte]
            simp only [↓reduceIte, heq]; omega
          · have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left (Ne.symm hbx)
            simp only [hbx, ↓reduceIte]
            have := ih hnd'.2 hx'; omega
      have h1 := hdiff (List.finRange 9) (fun a => sumNat (pref.map (fun j => c j a))) (p - W)
        (List.nodup_finRange 9) (List.mem_finRange x)
      unfold finSumNat
      change sumNat ((List.finRange 9).map (fun a => if a = x then p - W else sumNat (pref.map (fun j => c j a)))) +
        sumNat (pref.map (fun j => c j x)) = (p - W) + pref.length * (p - 1)
      rw [h1, hc_double]
    refine ⟨u, m, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp [u]; split <;> omega
    · rw [hu_sum]
      cases pref with
      | nil => exact absurd rfl hpref_ne
      | cons _ _ => simp
    · intro a
      dsimp [m]
      by_cases hax : a = x
      · subst hax; simp only [↓reduceIte]; omega
      · simp only [hax, ↓reduceIte]
        have hpair_d : delta x + delta a ≤ R - 1 := by
          have := finSumNat_ge_pair (Ne.symm hax) delta; omega
        have hca_le_w : ∀ j ∈ pref, c j a ≤ w j := by
          intro j _
          have h1 := finSumNat_ge_pair (Ne.symm hax) (c j)
          have h2 := (hcerts j).1
          dsimp [w]; omega
        have hle_W : sumNat (pref.map (fun j => c j a)) ≤ W :=
          sumNat_le_sumNat pref (fun j => c j a) w hca_le_w
        omega
    · rw [hu_sum]
      have hmul_sub : pref.length * p = pref.length + pref.length * (p - 1) := by
        have h1 : p = 1 + (p - 1) := by omega
        calc pref.length * p = pref.length * (1 + (p - 1)) := by rw [← h1]
          _ = pref.length * 1 + pref.length * (p - 1) := Nat.mul_add _ _ _
          _ = pref.length + pref.length * (p - 1) := by rw [Nat.mul_one]
      omega
    · -- Modular zero-sum: `add3 (finSum3 u y) (finSum3 m X) ≡ 0 (mod p)`
      have hfu : finSum3 u y = weightedSum3 (pref.map (fun _ => (1 : Int))) (pref.map y) := by
        unfold finSum3
        have hmap : (List.finRange R).map (fun j => (u j : Int)) =
            (List.finRange R).map (fun j => if pref.contains j then (1 : Int) else 0) := by
          apply List.map_congr_left; intro j _; dsimp [u]; split <;> rfl
        rw [hmap]
        exact weightedSum3_sublist_indicator y pref (List.finRange R) hpref_sub (List.nodup_finRange R)
      let cxSum : Nat := sumNat (pref.map (fun j => c j x))
      have hfm : finSum3 m X =
          add3 (weightedSum3 ((List.finRange 9).map (fun a => (sumNat (pref.map (fun j => c j a)) : Int)))
                             ((List.finRange 9).map X))
               (smul3 (((p - W : Nat) : Int) - (cxSum : Int)) (X x)) := by
        unfold finSum3
        have hmap : (List.finRange 9).map (fun a => (m a : Int)) =
            (List.finRange 9).map (fun a =>
              (sumNat (pref.map (fun j => c j a)) : Int) +
              (if a = x then (((p - W : Nat) : Int) - (cxSum : Int)) else 0)) := by
          apply List.map_congr_left
          intro a _
          dsimp [m, cxSum]
          by_cases hax : a = x
          · subst hax; simp only [↓reduceIte]; omega
          · simp only [hax, ↓reduceIte]; omega
        rw [hmap, weightedSum3_add,
          weightedSum3_ite_single x (((p - W : Nat) : Int) - (cxSum : Int)) X
            (List.finRange 9) (List.nodup_finRange 9) (List.mem_finRange x)]
      rw [hfu, hfm]
      have hassoc : ∀ A B C : Pt3, add3 A (add3 B C) = add3 (add3 A B) C := by
        intro A B C; simp only [add3, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
      rw [hassoc, sum_certs_add3]
      have hcoef : (((p - W : Nat) : Int) - (cxSum : Int)) = (1 - (pref.length : Int)) * (p : Int) := by
        have h1 : (W : Int) + (cxSum : Int) = (pref.length : Int) * (p : Int) := by
          have : ((W + cxSum : Nat) : Int) = ((pref.length * p : Nat) : Int) := congrArg (Int.ofNat) hW_plus_cx
          simp only [Int.natCast_add, Int.natCast_mul] at this
          exact this
        have h2 : ((p - W : Nat) : Int) = (p : Int) - (W : Int) := by omega
        have h3 : (1 - (pref.length : Int)) * (p : Int) = (p : Int) - (pref.length : Int) * (p : Int) := by
          rw [Int.sub_mul, Int.one_mul]
        omega
      rw [hcoef]
      exact cong3_add p _ _
        (foldr_cong3 p (fun j => add3 (y j) (finSum3 (c j) X)) (fun j => (hcerts j).2) pref)
        (cong3_smul_p p (1 - (pref.length : Int)) (X x))

/-- Exact `p`-hollowness lower bound of `X(d₁₂, d₁₃, d₂₃)` for all odd moduli coprime to `d_{ij}`. -/
theorem prism_p_hollow_lower_bound :
    ∀ (p : Nat) (d12 d13 d23 : Int) (m : Fin 9 → Nat),
      p ≥ 3 → p % 2 = 1 →
      (∀ t : Int, (p : Int) ∣ t * d12 → (p : Int) ∣ t) →
      (∀ t : Int, (p : Int) ∣ t * d13 → (p : Int) ∣ t) →
      (∀ t : Int, (p : Int) ∣ t * d23 → (p : Int) ∣ t) →
      finSumNat m = p →
      Cong3 p (finSum3 m (prismModel9 d12 d13 d23)) (0, 0, 0) →
      ∃ i : Fin 9, m i = p := by
  intro p d12 d13 d23 m hp hodd hc12 hc13 hc23 hsum hcong
  let m0 := m 0; let m1 := m 1; let m2 := m 2
  let m3 := m 3; let m4 := m 4; let m5 := m 5
  let m6 := m 6; let m7 := m 7; let m8 := m 8
  have hsum' : m0 + m1 + m2 + m3 + m4 + m5 + m6 + m7 + m8 = p := by
    unfold finSumNat at hsum
    change m0 + (m1 + (m2 + (m3 + (m4 + (m5 + (m6 + (m7 + (m8 + 0)))))))) = p at hsum
    omega
  have hcoords : finSum3 m (prismModel9 d12 d13 d23) =
      (((2 * m1 + m3 + m4 + m7 + m8 : Nat) : Int),
       ((2 * m2 + m5 + m6 + m7 + m8 : Nat) : Int),
       ((m3 : Int) - (m4 : Int)) * d12 + ((m5 : Int) - (m6 : Int)) * d13 + ((m7 : Int) - (m8 : Int)) * d23) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (m0 : Int) * 0 + ((m1 : Int) * 2 + ((m2 : Int) * 0 + ((m3 : Int) * 1 +
        ((m4 : Int) * 1 + ((m5 : Int) * 0 + ((m6 : Int) * 0 + ((m7 : Int) * 1 +
        ((m8 : Int) * 1 + 0)))))))) = ((2 * m1 + m3 + m4 + m7 + m8 : Nat) : Int)
      omega
    · change (m0 : Int) * 0 + ((m1 : Int) * 0 + ((m2 : Int) * 2 + ((m3 : Int) * 0 +
        ((m4 : Int) * 0 + ((m5 : Int) * 1 + ((m6 : Int) * 1 + ((m7 : Int) * 1 +
        ((m8 : Int) * 1 + 0)))))))) = ((2 * m2 + m5 + m6 + m7 + m8 : Nat) : Int)
      omega
    · change (m0 : Int) * 0 + ((m1 : Int) * 0 + ((m2 : Int) * 0 + ((m3 : Int) * d12 +
        ((m4 : Int) * (-d12) + ((m5 : Int) * d13 + ((m6 : Int) * (-d13) + ((m7 : Int) * d23 +
        ((m8 : Int) * (-d23) + 0)))))))) =
        ((m3 : Int) - (m4 : Int)) * d12 + ((m5 : Int) - (m6 : Int)) * d13 + ((m7 : Int) - (m8 : Int)) * d23
      grind
  rw [hcoords] at hcong
  rcases hcong with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, hkz⟩
  simp only [Int.sub_zero] at hk1 hk2 hkz
  have hk1_nn : k1 ≥ 0 := by
    by_cases h : k1 < 0
    · have := Int.mul_neg_of_pos_of_neg (show (p : Int) > 0 by omega) h; omega
    · omega
  have hk2_nn : k2 ≥ 0 := by
    by_cases h : k2 < 0
    · have := Int.mul_neg_of_pos_of_neg (show (p : Int) > 0 by omega) h; omega
    · omega
  have hk12_le : k1 + k2 ≤ 2 := by
    have hsum_le : ((2 * m1 + m3 + m4 + m7 + m8 : Nat) : Int) +
        ((2 * m2 + m5 + m6 + m7 + m8 : Nat) : Int) ≤ 2 * (p : Int) := by omega
    have hmul : (p : Int) * (k1 + k2) ≤ (p : Int) * 2 := by rw [Int.mul_add]; omega
    by_cases hgt : k1 + k2 > 2
    · have := Int.mul_lt_mul_of_pos_left hgt (show (p : Int) > 0 by omega); omega
    · omega
  -- Helper for an edge case: `m_a + m_b = p - 2 * c`, `p ∣ (m_a - m_b) * d` ⇒ `m_a = p ∨ m_b = p`
  have hedge : ∀ (ma mb c : Nat) (d : Int),
      ma + mb + 2 * c = p →
      (∀ t : Int, (p : Int) ∣ t * d → (p : Int) ∣ t) →
      (p : Int) ∣ ((ma : Int) - (mb : Int)) * d →
      ma = p ∨ mb = p := by
    intro ma mb c d htot hcop hdvd
    rcases hcop ((ma : Int) - (mb : Int)) hdvd with ⟨q, hq⟩
    have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by
      have hlo : -(p : Int) ≤ (p : Int) * q := by omega
      have hhi : (p : Int) * q ≤ (p : Int) := by omega
      have hq_ge : q ≥ -1 := by
        by_cases h : q < -1
        · have := Int.mul_lt_mul_of_pos_left h (show (p : Int) > 0 by omega); omega
        · omega
      have hq_le : q ≤ 1 := by
        by_cases h : q > 1
        · have := Int.mul_lt_mul_of_pos_left h (show (p : Int) > 0 by omega); omega
        · omega
      omega
    rcases hq_cases with rfl | rfl | rfl
    · right; omega
    · omega
    · left; omega
  have hk_cases : (k1 = 0 ∧ k2 = 0) ∨ (k1 = 2 ∧ k2 = 0) ∨ (k1 = 0 ∧ k2 = 2) ∨
      (k1 = 1 ∧ k2 = 0) ∨ (k1 = 0 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 1) := by omega
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, by change m0 = p; omega⟩
  · exact ⟨1, by change m1 = p; omega⟩
  · exact ⟨2, by change m2 = p; omega⟩
  · -- Edge 0-1: m2 = m5 = m6 = m7 = m8 = 0, m0 = m1
    have hzero : m2 = 0 ∧ m5 = 0 ∧ m6 = 0 ∧ m7 = 0 ∧ m8 = 0 := by omega
    rcases hzero with ⟨hm2, hm5, hm6, hm7, hm8⟩
    have hkz' : (p : Int) ∣ ((m3 : Int) - (m4 : Int)) * d12 := by
      have : ((m3 : Int) - (m4 : Int)) * d12 + ((m5 : Int) - (m6 : Int)) * d13 +
          ((m7 : Int) - (m8 : Int)) * d23 = ((m3 : Int) - (m4 : Int)) * d12 := by
        rw [hm5, hm6, hm7, hm8]; simp
      rwa [this] at hkz
    rcases hedge m3 m4 m1 d12 (by omega) hc12 hkz' with h3 | h4
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
  · -- Edge 0-2: m1 = m3 = m4 = m7 = m8 = 0, m0 = m2
    have hzero : m1 = 0 ∧ m3 = 0 ∧ m4 = 0 ∧ m7 = 0 ∧ m8 = 0 := by omega
    rcases hzero with ⟨hm1, hm3, hm4, hm7, hm8⟩
    have hkz' : (p : Int) ∣ ((m5 : Int) - (m6 : Int)) * d13 := by
      have : ((m3 : Int) - (m4 : Int)) * d12 + ((m5 : Int) - (m6 : Int)) * d13 +
          ((m7 : Int) - (m8 : Int)) * d23 = ((m5 : Int) - (m6 : Int)) * d13 := by
        rw [hm3, hm4, hm7, hm8]; simp
      rwa [this] at hkz
    rcases hedge m5 m6 m2 d13 (by omega) hc13 hkz' with h5 | h6
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
  · -- Edge 1-2: m0 = m3 = m4 = m5 = m6 = 0, m1 = m2
    have hzero : m0 = 0 ∧ m3 = 0 ∧ m4 = 0 ∧ m5 = 0 ∧ m6 = 0 := by omega
    rcases hzero with ⟨hm0, hm3, hm4, hm5, hm6⟩
    have hkz' : (p : Int) ∣ ((m7 : Int) - (m8 : Int)) * d23 := by
      have : ((m3 : Int) - (m4 : Int)) * d12 + ((m5 : Int) - (m6 : Int)) * d13 +
          ((m7 : Int) - (m8 : Int)) * d23 = ((m7 : Int) - (m8 : Int)) * d23 := by
        rw [hm3, hm4, hm5, hm6]; simp
      rwa [this] at hkz
    rcases hedge m7 m8 m1 d23 (by omega) hc23 hkz' with h7 | h8
    · exact ⟨7, h7⟩
    · exact ⟨8, h8⟩

/-- Complete local stability core (Section 2 & Section 7). -/
theorem local_stability_core : LocalStabilityCoreStatement := by
  refine ⟨?_, ?_, ?_, general_deficit_absorption_lemma, prism_p_hollow_lower_bound⟩
  · dsimp only
    intro q r n1 n2 n3 m12 m13 m23 hF12 hF13 hF23 hL12 hL13 hL23 htot
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro q D' k l B C hB hC htot; omega
  · intro p r hp hr h1000
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩

end EGZ3D.AbsorptionAndLocal
