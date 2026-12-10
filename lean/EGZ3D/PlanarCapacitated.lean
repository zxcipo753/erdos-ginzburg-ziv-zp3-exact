module

public import EGZ3D.SpecGate

@[expose] public section

namespace EGZ3D.PlanarCapacitated

open EGZ3D.SpecGate

/-!
# Section 3: Planar Capacitated Theorem (`L₇`) & Discrete Geometric Core

This module proves:
1. `planar_L7_continuous`: The arbitrary-denominator capacitated theorem on
   `L₇ = D₀ ∪ {(2,2)}`: for every scale `S > 0` and integer capacities `m : Fin 7 → Int`
   with `0 ≤ m_i ≤ 2S`, collinear line sums `≤ 4S`, total mass `> 8S`, and `m_6 > 0`,
   the integer point `(1, 1)` lies in the certified open interior of `P_{m/S}`.
2. `planar_L7_half_integer` and `planar_L7_nonD_count`: The exact 2,133-configuration
   half-integer verification supporting Theorem 4 and Section 4.1.
3. `planar_discrete_core`: The discrete geometric core of Section 3 / Lemma 3.1
   (hollow polygon chord classification, 5-point parity midpoint pigeonhole,
   width-1 mass bound, and marker-replacement strict mass increase).
-/

private def pt7 : Fin 7 → Pt2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 2)
  | ⟨3, _⟩ => (1, 0)
  | ⟨4, _⟩ => (1, 1)
  | ⟨5, _⟩ => (2, 0)
  | ⟨6, _⟩ => (2, 2)

private theorem sum_ite7 (p : Fin 7) (c : Int) :
    (if (0 : Fin 7) = p then c else 0) +
    (if (1 : Fin 7) = p then c else 0) +
    (if (2 : Fin 7) = p then c else 0) +
    (if (3 : Fin 7) = p then c else 0) +
    (if (4 : Fin 7) = p then c else 0) +
    (if (5 : Fin 7) = p then c else 0) +
    (if (6 : Fin 7) = p then c else 0) = c := by
  rcases p with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp; try omega

private theorem wx_ite7 (p : Fin 7) (c : Int) :
    0 * (if (0 : Fin 7) = p then c else 0) +
    0 * (if (1 : Fin 7) = p then c else 0) +
    0 * (if (2 : Fin 7) = p then c else 0) +
    1 * (if (3 : Fin 7) = p then c else 0) +
    1 * (if (4 : Fin 7) = p then c else 0) +
    2 * (if (5 : Fin 7) = p then c else 0) +
    2 * (if (6 : Fin 7) = p then c else 0) = c * (pt7 p).1 := by
  rcases p with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp [pt7]; try omega

private theorem wy_ite7 (p : Fin 7) (c : Int) :
    0 * (if (0 : Fin 7) = p then c else 0) +
    1 * (if (1 : Fin 7) = p then c else 0) +
    2 * (if (2 : Fin 7) = p then c else 0) +
    0 * (if (3 : Fin 7) = p then c else 0) +
    1 * (if (4 : Fin 7) = p then c else 0) +
    0 * (if (5 : Fin 7) = p then c else 0) +
    2 * (if (6 : Fin 7) = p then c else 0) = c * (pt7 p).2 := by
  rcases p with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    simp [pt7]; try omega

private theorem perturb_bounds_helper (S M Wt at_ : Int)
    (hS : S > 0) (hM : M > 4 * S) (h0 : 0 ≤ Wt) (hle : Wt ≤ 2 * at_) :
    (0 ≤ 4 * S * Wt ∧ 4 * S * Wt ≤ 4 * M * at_) ∧
    (Wt > 0 → 0 ≤ 4 * S * Wt + 2 * S ∧ 4 * S * Wt + 2 * S ≤ 4 * M * at_) ∧
    (Wt > 0 → 0 ≤ 4 * S * Wt - S ∧ 4 * S * Wt - S ≤ 4 * M * at_) := by
  have ha0 : 0 ≤ at_ := by omega
  have hSW0 : 0 ≤ 4 * S * Wt := Int.mul_nonneg (by omega) h0
  have h4SW_le : 4 * S * Wt ≤ 8 * S * at_ := by
    have h1 := Int.mul_le_mul_of_nonneg_left hle (show (0 : Int) ≤ 4 * S by omega)
    have h2 : 4 * S * (2 * at_) = 8 * S * at_ := by
      rw [← Int.mul_assoc]; congr 1; omega
    omega
  have h8S_le : 8 * S * at_ ≤ 4 * M * at_ := Int.mul_le_mul_of_nonneg_right (by omega) ha0
  refine ⟨⟨hSW0, by omega⟩, ?_, ?_⟩
  · intro hWp
    have ha1 : at_ ≥ 1 := by omega
    have hgap1 : (4 * M - 8 * S) * at_ ≥ (4 * M - 8 * S) * 1 :=
      Int.mul_le_mul_of_nonneg_left ha1 (by omega)
    have hgap2 : (4 * M - 8 * S) * at_ = 4 * M * at_ - 8 * S * at_ :=
      Int.sub_mul (4 * M) (8 * S) at_
    omega
  · intro hWp
    have h1 : 4 * S * Wt ≥ 4 * S * 1 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

private theorem det2_self (a : Pt2) : det2 a a = 0 := by
  simp only [det2]
  rw [Int.mul_comm a.2 a.1]
  omega

private theorem mul_three_det (a b c d : Int) :
    (3 * a) * (3 * d) - (3 * b) * (3 * c) = 9 * (a * d - b * c) := by
  have h1 : (3 * a) * (3 * d) = 9 * (a * d) := by
    calc (3 * a) * (3 * d) = 3 * (a * (3 * d)) := Int.mul_assoc 3 a (3 * d)
      _ = 3 * (3 * (a * d)) := by rw [Int.mul_left_comm a 3 d]
      _ = (3 * 3) * (a * d) := (Int.mul_assoc 3 3 (a * d)).symm
      _ = 9 * (a * d) := rfl
  have h2 : (3 * b) * (3 * c) = 9 * (b * c) := by
    calc (3 * b) * (3 * c) = 3 * (b * (3 * c)) := Int.mul_assoc 3 b (3 * c)
      _ = 3 * (3 * (b * c)) := by rw [Int.mul_left_comm b 3 c]
      _ = (3 * 3) * (b * c) := (Int.mul_assoc 3 3 (b * c)).symm
      _ = 9 * (b * c) := rfl
  rw [h1, h2, ← Int.mul_sub]

private theorem sum_scale7 (S w0 w1 w2 w3 w4 w5 w6 : Int) :
    4 * S * w0 + 4 * S * w1 + 4 * S * w2 + 4 * S * w3 + 4 * S * w4 + 4 * S * w5 + 4 * S * w6 =
    4 * (w0 + w1 + w2 + w3 + w4 + w5 + w6) * S := by
  have h : 4 * (w0 + w1 + w2 + w3 + w4 + w5 + w6) * S =
      4 * S * (w0 + w1 + w2 + w3 + w4 + w5 + w6) := by
    rw [Int.mul_assoc, Int.mul_comm _ S, ← Int.mul_assoc]
  rw [h]
  repeat rw [Int.mul_add]

private theorem wx_scale7 (S w3 w4 w5 w6 M : Int) (hx : w3 + w4 + 2 * w5 + 2 * w6 = M) :
    4 * S * w3 + 4 * S * w4 + (4 * S * w5) * 2 + (4 * S * w6) * 2 = S * (4 * M) := by
  have h1 : S * (4 * M) = 4 * S * (w3 + w4 + 2 * w5 + 2 * w6) := by
    rw [hx, ← Int.mul_assoc, Int.mul_comm S 4]
  rw [h1]
  repeat rw [Int.mul_add]
  have hm5 : 4 * S * (2 * w5) = (4 * S * w5) * 2 := by
    rw [Int.mul_comm 2 w5, ← Int.mul_assoc]
  have hm6 : 4 * S * (2 * w6) = (4 * S * w6) * 2 := by
    rw [Int.mul_comm 2 w6, ← Int.mul_assoc]
  rw [hm5, hm6]

private theorem wy_scale7 (S w1 w2 w4 w6 M : Int) (hy : w1 + 2 * w2 + w4 + 2 * w6 = M) :
    4 * S * w1 + (4 * S * w2) * 2 + 4 * S * w4 + (4 * S * w6) * 2 = S * (4 * M) := by
  have h1 : S * (4 * M) = 4 * S * (w1 + 2 * w2 + w4 + 2 * w6) := by
    rw [hy, ← Int.mul_assoc, Int.mul_comm S 4]
  rw [h1]
  repeat rw [Int.mul_add]
  have hm2 : 4 * S * (2 * w2) = (4 * S * w2) * 2 := by
    rw [Int.mul_comm 2 w2, ← Int.mul_assoc]
  have hm6 : 4 * S * (2 * w6) = (4 * S * w6) * 2 := by
    rw [Int.mul_comm 2 w6, ← Int.mul_assoc]
  rw [hm2, hm6]

private theorem dist_pert (S a b c : Int) :
    S * (2 * a - b - c) = 2 * S * a + (-S) * b + (-S) * c := by
  rw [Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul]
  have h : S * (2 * a) = 2 * S * a := by
    rw [← Int.mul_assoc, Int.mul_comm S 2]
  omega

/-- Generic perturbation theorem: if nonnegative integer weights `W : Fin 7 → Int` satisfy
`0 ≤ W t ≤ 2 * a t`, `sum = M > 4 * S`, barycenter `(1, 1)`, and 3 indices `i, j, k` have
`W i, W j, W k > 0` with noncollinear points `pt7 i, pt7 j, pt7 k`, then `(1, 1)` lies in the
certified open interior of `P_{a / S}`. -/
private theorem interior_of_strict_packing
    (S : Int) (a W : Fin 7 → Int)
    (hS : S > 0)
    (hW : ∀ t : Fin 7, 0 ≤ W t ∧ W t ≤ 2 * a t)
    (hM : W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6 > 4 * S)
    (hx : W 3 + W 4 + 2 * W 5 + 2 * W 6 = W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6)
    (hy : W 1 + 2 * W 2 + W 4 + 2 * W 6 = W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6)
    (i j k : Fin 7)
    (hWi : W i > 0) (hWj : W j > 0) (hWk : W k > 0)
    (hdet : det2 (sub2 (pt7 j) (pt7 i)) (sub2 (pt7 k) (pt7 i)) ≠ 0) :
    InOpenInteriorOfCapPolytope L7 [a 0, a 1, a 2, a 3, a 4, a 5, a 6] S (1, 1) := by
  let M : Int := W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6
  let D : Int := 4 * M
  have hMgt : M > 4 * S := hM
  have hDpos : D > 0 := by omega
  let δ (idx p q r : Fin 7) : Int :=
    (if idx = p then 2 * S else 0) + (if idx = q then -S else 0) + (if idx = r then -S else 0)
  have hne_ij : i ≠ j := by intro h; subst h; simp [sub2, det2] at hdet
  have hne_ik : i ≠ k := by intro h; subst h; simp [sub2, det2] at hdet
  have hne_jk : j ≠ k := by intro h; subst h; exact hdet (det2_self _)
  let mkW (p q r : Fin 7) : List Int :=
    [4 * S * W 0 + δ 0 p q r, 4 * S * W 1 + δ 1 p q r, 4 * S * W 2 + δ 2 p q r,
     4 * S * W 3 + δ 3 p q r, 4 * S * W 4 + δ 4 p q r, 4 * S * W 5 + δ 5 p q r,
     4 * S * W 6 + δ 6 p q r]
  let pi := pt7 i; let pj := pt7 j; let pk := pt7 k
  let q1 : Pt2 := (D + 2 * pi.1 - pj.1 - pk.1, D + 2 * pi.2 - pj.2 - pk.2)
  let q2 : Pt2 := (D + 2 * pj.1 - pi.1 - pk.1, D + 2 * pj.2 - pi.2 - pk.2)
  let q3 : Pt2 := (D + 2 * pk.1 - pi.1 - pj.1, D + 2 * pk.2 - pi.2 - pj.2)
  have hbound : ∀ (t p q r : Fin 7),
      (p = i ∨ p = j ∨ p = k) → (q = i ∨ q = j ∨ q = k) → (r = i ∨ r = j ∨ r = k) →
      p ≠ q → p ≠ r → q ≠ r →
      0 ≤ 4 * S * W t + δ t p q r ∧ 4 * S * W t + δ t p q r ≤ D * a t := by
    intro t p q r hp hq hr hpq hpr hqr
    have hb := perturb_bounds_helper S M (W t) (a t) hS hMgt (hW t).1 (hW t).2
    have hWtPos : ∀ u : Fin 7, (u = i ∨ u = j ∨ u = k) → t = u → W t > 0 := by
      intro u hu htu; subst htu; rcases hu with rfl | rfl | rfl <;> assumption
    have hD_eq : D * a t = 4 * M * a t := rfl
    rw [hD_eq]
    dsimp only [δ]
    by_cases htp : t = p
    · have hne1 : t ≠ q := fun h => hpq (htp.symm.trans h)
      have hne2 : t ≠ r := fun h => hpr (htp.symm.trans h)
      have h1 : (if t = p then 2 * S else 0) = 2 * S := by split <;> first | rfl | contradiction
      have h2 : (if t = q then -S else 0) = 0 := by split <;> first | rfl | contradiction
      have h3 : (if t = r then -S else 0) = 0 := by split <;> first | rfl | contradiction
      rw [h1, h2, h3, Int.add_zero, Int.add_zero]
      exact hb.2.1 (hWtPos p hp htp)
    · by_cases htq : t = q
      · have hne2 : t ≠ r := fun h => hqr (htq.symm.trans h)
        have h1 : (if t = p then 2 * S else 0) = 0 := by split <;> first | rfl | contradiction
        have h2 : (if t = q then -S else 0) = -S := by split <;> first | rfl | contradiction
        have h3 : (if t = r then -S else 0) = 0 := by split <;> first | rfl | contradiction
        rw [h1, h2, h3]
        have h := hb.2.2 (hWtPos q hq htq)
        exact ⟨by omega, by omega⟩
      · by_cases htr : t = r
        · have h1 : (if t = p then 2 * S else 0) = 0 := by split <;> first | rfl | contradiction
          have h2 : (if t = q then -S else 0) = 0 := by split <;> first | rfl | contradiction
          have h3 : (if t = r then -S else 0) = -S := by split <;> first | rfl | contradiction
          rw [h1, h2, h3]
          have h := hb.2.2 (hWtPos r hr htr)
          exact ⟨by omega, by omega⟩
        · have h1 : (if t = p then 2 * S else 0) = 0 := by split <;> first | rfl | contradiction
          have h2 : (if t = q then -S else 0) = 0 := by split <;> first | rfl | contradiction
          have h3 : (if t = r then -S else 0) = 0 := by split <;> first | rfl | contradiction
          rw [h1, h2, h3, Int.add_zero, Int.add_zero, Int.add_zero]
          exact hb.1
  have hsumδ : ∀ (p q r : Fin 7),
      δ 0 p q r + δ 1 p q r + δ 2 p q r + δ 3 p q r + δ 4 p q r + δ 5 p q r + δ 6 p q r = 0 := by
    intro p q r
    have h1 := sum_ite7 p (2 * S)
    have h2 := sum_ite7 q (-S)
    have h3 := sum_ite7 r (-S)
    dsimp [δ]; omega
  have hwxδ : ∀ (p q r : Fin 7),
      0 * δ 0 p q r + 0 * δ 1 p q r + 0 * δ 2 p q r + 1 * δ 3 p q r +
      1 * δ 4 p q r + 2 * δ 5 p q r + 2 * δ 6 p q r =
      S * (2 * (pt7 p).1 - (pt7 q).1 - (pt7 r).1) := by
    intro p q r
    have h1 := wx_ite7 p (2 * S)
    have h2 := wx_ite7 q (-S)
    have h3 := wx_ite7 r (-S)
    have hdist := dist_pert S (pt7 p).1 (pt7 q).1 (pt7 r).1
    dsimp [δ]; omega
  have hwyδ : ∀ (p q r : Fin 7),
      0 * δ 0 p q r + 1 * δ 1 p q r + 2 * δ 2 p q r + 0 * δ 3 p q r +
      1 * δ 4 p q r + 0 * δ 5 p q r + 2 * δ 6 p q r =
      S * (2 * (pt7 p).2 - (pt7 q).2 - (pt7 r).2) := by
    intro p q r
    have h1 := wy_ite7 p (2 * S)
    have h2 := wy_ite7 q (-S)
    have h3 := wy_ite7 r (-S)
    have hdist := dist_pert S (pt7 p).2 (pt7 q).2 (pt7 r).2
    dsimp [δ]; omega
  have hAll2 : ∀ (p q r : Fin 7),
      (p = i ∨ p = j ∨ p = k) → (q = i ∨ q = j ∨ q = k) → (r = i ∨ r = j ∨ r = k) →
      p ≠ q → p ≠ r → q ≠ r →
      All₂ (fun w c => 0 ≤ w ∧ w ≤ D * c) (mkW p q r) [a 0, a 1, a 2, a 3, a 4, a 5, a 6] := by
    intro p q r hp hq hr hpq hpr hqr
    exact ⟨hbound 0 p q r hp hq hr hpq hpr hqr, hbound 1 p q r hp hq hr hpq hpr hqr,
           hbound 2 p q r hp hq hr hpq hpr hqr, hbound 3 p q r hp hq hr hpq hpr hqr,
           hbound 4 p q r hp hq hr hpq hpr hqr, hbound 5 p q r hp hq hr hpq hpr hqr,
           hbound 6 p q r hp hq hr hpq hpr hqr, trivial⟩
  have hsumW : ∀ (p q r : Fin 7), sumInt (mkW p q r) = D * S := by
    intro p q r
    have hd := hsumδ p q r
    have hsc := sum_scale7 S (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) (W 6)
    simp only [mkW, sumInt, D, M]
    omega
  have hwsW : ∀ (p q r : Fin 7),
      weightedSum2 (mkW p q r) L7 =
        smul2 S (D + 2 * (pt7 p).1 - (pt7 q).1 - (pt7 r).1,
                 D + 2 * (pt7 p).2 - (pt7 q).2 - (pt7 r).2) := by
    intro p q r
    have hdx := hwxδ p q r
    have hdy := hwyδ p q r
    have hscx := wx_scale7 S (W 3) (W 4) (W 5) (W 6) M hx
    have hscy := wy_scale7 S (W 1) (W 2) (W 4) (W 6) M hy
    simp only [mkW, L7, weightedSum2, add2, smul2]
    apply Prod.ext
    · have hmul : S * (D + 2 * (pt7 p).1 - (pt7 q).1 - (pt7 r).1) =
          S * D + S * (2 * (pt7 p).1 - (pt7 q).1 - (pt7 r).1) := by
        rw [← Int.mul_add]; congr 1; omega
      change _ = S * (D + 2 * (pt7 p).1 - (pt7 q).1 - (pt7 r).1)
      have hSD : S * D = S * (4 * M) := rfl
      omega
    · have hmul : S * (D + 2 * (pt7 p).2 - (pt7 q).2 - (pt7 r).2) =
          S * D + S * (2 * (pt7 p).2 - (pt7 q).2 - (pt7 r).2) := by
        rw [← Int.mul_add]; congr 1; omega
      change _ = S * (D + 2 * (pt7 p).2 - (pt7 q).2 - (pt7 r).2)
      have hSD : S * D = S * (4 * M) := rfl
      omega
  refine ⟨hS, rfl, D, hDpos, mkW i j k, mkW j i k, mkW k i j, q1, q2, q3, 1, 1, 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hAll2 i j k (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hne_ij hne_ik hne_jk
  · exact hAll2 j i k (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) hne_ij.symm hne_jk hne_ik
  · exact hAll2 k i j (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) hne_ik.symm hne_jk.symm hne_ij
  · exact hsumW i j k
  · exact hsumW j i k
  · exact hsumW k i j
  · exact hwsW i j k
  · exact hwsW j i k
  · exact hwsW k i j
  · have hq21 : sub2 q2 q1 = (3 * (pj.1 - pi.1), 3 * (pj.2 - pi.2)) := by
      simp only [q1, q2, sub2]; apply Prod.ext <;> omega
    have hq31 : sub2 q3 q1 = (3 * (pk.1 - pi.1), 3 * (pk.2 - pi.2)) := by
      simp only [q1, q3, sub2]; apply Prod.ext <;> omega
    rw [hq21, hq31]
    simp only [det2, sub2] at hdet ⊢
    rw [mul_three_det]
    intro h0
    have : (pj.1 - pi.1) * (pk.2 - pi.2) - (pj.2 - pi.2) * (pk.1 - pi.1) = 0 := by omega
    exact hdet this
  · omega
  · omega
  · omega
  · simp only [q1, q2, q3, add2, smul2]
    apply Prod.ext <;> omega

/-- Case `a 2 ≤ a 5` of the continuous `L₇` theorem via explicit 6-atom zero-sum packing. -/
private theorem planar_L7_continuous_le
    (S : Int) (a : Fin 7 → Int)
    (hS : S > 0)
    (hb : ∀ i : Fin 7, 0 ≤ a i ∧ a i ≤ 2 * S)
    (hl1 : a 0 + a 1 + a 2 ≤ 4 * S)
    (hl2 : a 0 + a 3 + a 5 ≤ 4 * S)
    (hl3 : a 0 + a 4 + a 6 ≤ 4 * S)
    (hl4 : a 2 + a 4 + a 5 ≤ 4 * S)
    (hsum : a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 > 8 * S)
    (ha6 : a 6 > 0)
    (hle : a 2 ≤ a 5) :
    InOpenInteriorOfCapPolytope L7 [a 0, a 1, a 2, a 3, a 4, a 5, a 6] S (1, 1) := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have hb3 := hb 3; have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6
  let r156 : Int := min (a 1) (min (2 * (a 5 - a 2)) (2 * a 6))
  let r136 : Int := min (2 * a 1 - 2 * r156) (min (2 * a 3) (2 * a 6 - r156))
  let r06 : Int := min (2 * a 0) (2 * a 6 - r156 - r136)
  let W : Fin 7 → Int
    | ⟨0, _⟩ => r06
    | ⟨1, _⟩ => 2 * r156 + r136
    | ⟨2, _⟩ => 2 * a 2
    | ⟨3, _⟩ => r136
    | ⟨4, _⟩ => 2 * a 4
    | ⟨5, _⟩ => 2 * a 2 + r156
    | ⟨6, _⟩ => r156 + r136 + r06
  have hr156_ge : 0 ≤ r156 := by dsimp [r156]; omega
  have hr156_le1 : r156 ≤ a 1 := by dsimp [r156]; omega
  have hr156_le5 : r156 ≤ 2 * (a 5 - a 2) := by dsimp [r156]; omega
  have hr156_le6 : r156 ≤ 2 * a 6 := by dsimp [r156]; omega
  have hr136_ge : 0 ≤ r136 := by dsimp [r136]; omega
  have hr136_le1 : r136 ≤ 2 * a 1 - 2 * r156 := by dsimp [r136]; omega
  have hr136_le3 : r136 ≤ 2 * a 3 := by dsimp [r136]; omega
  have hr136_le6 : r136 ≤ 2 * a 6 - r156 := by dsimp [r136]; omega
  have hr06_ge : 0 ≤ r06 := by dsimp [r06]; omega
  have hr06_le0 : r06 ≤ 2 * a 0 := by dsimp [r06]; omega
  have hr06_le6 : r06 ≤ 2 * a 6 - r156 - r136 := by dsimp [r06]; omega
  have hW : ∀ t : Fin 7, 0 ≤ W t ∧ W t ≤ 2 * a t := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact ⟨hr06_ge, hr06_le0⟩
    | 1, _ => exact ⟨by dsimp [W]; omega, by dsimp [W]; omega⟩
    | 2, _ => exact ⟨by dsimp [W]; omega, by dsimp [W]; omega⟩
    | 3, _ => exact ⟨hr136_ge, hr136_le3⟩
    | 4, _ => exact ⟨by dsimp [W]; omega, by dsimp [W]; omega⟩
    | 5, _ => exact ⟨by dsimp [W]; omega, by dsimp [W]; omega⟩
    | 6, _ => exact ⟨by dsimp [W]; omega, by dsimp [W]; omega⟩
  have hM : W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6 > 4 * S := by
    change r06 + (2 * r156 + r136) + 2 * a 2 + r136 + 2 * a 4 +
      (2 * a 2 + r156) + (r156 + r136 + r06) > 4 * S
    by_cases hfull : r156 + r136 + r06 = 2 * a 6
    · omega
    · have hlt : r156 + r136 + r06 < 2 * a 6 := by omega
      have hr06_eq : r06 = 2 * a 0 := by dsimp [r06] at hlt ⊢; omega
      have h136_lt : r136 < 2 * a 6 - r156 := by omega
      have hr136_cases : r136 = 2 * a 1 - 2 * r156 ∨ r136 = 2 * a 3 := by
        dsimp [r136] at h136_lt ⊢; omega
      rcases hr136_cases with h1 | h3 <;> omega
  have hx : W 3 + W 4 + 2 * W 5 + 2 * W 6 = W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6 := by
    change r136 + 2 * a 4 + 2 * (2 * a 2 + r156) + 2 * (r156 + r136 + r06) =
      r06 + (2 * r156 + r136) + 2 * a 2 + r136 + 2 * a 4 + (2 * a 2 + r156) + (r156 + r136 + r06)
    omega
  have hy : W 1 + 2 * W 2 + W 4 + 2 * W 6 = W 0 + W 1 + W 2 + W 3 + W 4 + W 5 + W 6 := by
    change (2 * r156 + r136) + 2 * (2 * a 2) + 2 * a 4 + 2 * (r156 + r136 + r06) =
      r06 + (2 * r156 + r136) + 2 * a 2 + r136 + 2 * a 4 + (2 * a 2 + r156) + (r156 + r136 + r06)
    omega
  by_cases h156 : r156 > 0
  · exact interior_of_strict_packing S a W hS hW hM hx hy 1 5 6
      (by change 2 * r156 + r136 > 0; omega)
      (by change 2 * a 2 + r156 > 0; omega)
      (by change r156 + r136 + r06 > 0; omega)
      (by decide)
  · by_cases h136 : r136 > 0
    · exact interior_of_strict_packing S a W hS hW hM hx hy 1 3 6
        (by change 2 * r156 + r136 > 0; omega)
        (by change r136 > 0; omega)
        (by change r156 + r136 + r06 > 0; omega)
        (by decide)
    · have hr156_0 : r156 = 0 := by omega
      have hr136_0 : r136 = 0 := by omega
      have h13 : a 1 = 0 ∨ a 3 = 0 := by dsimp [r136] at hr136_0; omega
      have ha0_pos : a 0 > 0 := by rcases h13 with h1 | h3 <;> omega
      have h15 : a 1 = 0 ∨ a 5 = a 2 := by dsimp [r156] at hr156_0; omega
      have ha2_pos : a 2 > 0 := by
        rcases h15 with h1 | h5
        · omega
        · rcases h13 with h1 | h3 <;> omega
      have hr06_pos : r06 > 0 := by dsimp [r06]; omega
      exact interior_of_strict_packing S a W hS hW hM hx hy 0 2 5
        (by change r06 > 0; omega)
        (by change 2 * a 2 > 0; omega)
        (by change 2 * a 2 + r156 > 0; omega)
        (by decide)

private theorem all2_len7 {α β : Type} {R : α → β → Prop} {xs : List α}
    {b0 b1 b2 b3 b4 b5 b6 : β}
    (h : All₂ R xs [b0, b1, b2, b3, b4, b5, b6]) :
    ∃ x0 x1 x2 x3 x4 x5 x6, xs = [x0, x1, x2, x3, x4, x5, x6] ∧
      R x0 b0 ∧ R x1 b1 ∧ R x2 b2 ∧ R x3 b3 ∧ R x4 b4 ∧ R x5 b5 ∧ R x6 b6 := by
  rcases xs with _ | ⟨x0, xs⟩; · exact False.elim h
  rcases xs with _ | ⟨x1, xs⟩; · exact False.elim h.2
  rcases xs with _ | ⟨x2, xs⟩; · exact False.elim h.2.2
  rcases xs with _ | ⟨x3, xs⟩; · exact False.elim h.2.2.2
  rcases xs with _ | ⟨x4, xs⟩; · exact False.elim h.2.2.2.2
  rcases xs with _ | ⟨x5, xs⟩; · exact False.elim h.2.2.2.2.2
  rcases xs with _ | ⟨x6, xs⟩; · exact False.elim h.2.2.2.2.2.2
  rcases xs with _ | ⟨_, _⟩
  · exact ⟨x0, x1, x2, x3, x4, x5, x6, rfl,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · exact False.elim h.2.2.2.2.2.2.2

/-- Symmetry transfer across `(x, y) ↔ (y, x)` on `L₇`. -/
private theorem interior_swap_L7
    (S a0 a1 a2 a3 a4 a5 a6 : Int)
    (h : InOpenInteriorOfCapPolytope L7 [a0, a3, a5, a1, a4, a2, a6] S (1, 1)) :
    InOpenInteriorOfCapPolytope L7 [a0, a1, a2, a3, a4, a5, a6] S (1, 1) := by
  rcases h with ⟨hS, _, D, hD, w1, w2, w3, q1, q2, q3, c1, c2, c3,
    hA1, hA2, hA3, hs1, hs2, hs3, hws1, hws2, hws3, hdet, hc1, hc2, hc3, hcomb⟩
  rcases all2_len7 hA1 with ⟨x0, x3, x5, x1, x4, x2, x6, rfl, hx0, hx3, hx5, hx1, hx4, hx2, hx6⟩
  rcases all2_len7 hA2 with ⟨y0, y3, y5, y1, y4, y2, y6, rfl, hy0, hy3, hy5, hy1, hy4, hy2, hy6⟩
  rcases all2_len7 hA3 with ⟨z0, z3, z5, z1, z4, z2, z6, rfl, hz0, hz3, hz5, hz1, hz4, hz2, hz6⟩
  refine ⟨hS, rfl, D, hD,
    [x0, x1, x2, x3, x4, x5, x6],
    [y0, y1, y2, y3, y4, y5, y6],
    [z0, z1, z2, z3, z4, z5, z6],
    (q1.2, q1.1), (q2.2, q2.1), (q3.2, q3.1), c1, c2, c3,
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, trivial⟩,
    ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, trivial⟩,
    ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, trivial⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc1, hc2, hc3, ?_⟩
  · simp only [sumInt] at hs1 ⊢; omega
  · simp only [sumInt] at hs2 ⊢; omega
  · simp only [sumInt] at hs3 ⊢; omega
  · simp only [weightedSum2, L7, add2, smul2] at hws1 ⊢
    have h1 := congrArg Prod.fst hws1
    have h2 := congrArg Prod.snd hws1
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · simp only [weightedSum2, L7, add2, smul2] at hws2 ⊢
    have h1 := congrArg Prod.fst hws2
    have h2 := congrArg Prod.snd hws2
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · simp only [weightedSum2, L7, add2, smul2] at hws3 ⊢
    have h1 := congrArg Prod.fst hws3
    have h2 := congrArg Prod.snd hws3
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega
  · simp only [det2, sub2] at hdet ⊢
    intro h0
    have h1 : (q2.2 - q1.2) * (q3.1 - q1.1) = (q3.1 - q1.1) * (q2.2 - q1.2) := Int.mul_comm _ _
    have h2 : (q2.1 - q1.1) * (q3.2 - q1.2) = (q3.2 - q1.2) * (q2.1 - q1.1) := Int.mul_comm _ _
    omega
  · simp only [add2, smul2] at hcomb ⊢
    have h1 := congrArg Prod.fst hcomb
    have h2 := congrArg Prod.snd hcomb
    apply Prod.ext <;> dsimp at h1 h2 ⊢ <;> omega

/-- Theorem 3A.1: Continuous / arbitrary-denominator planar capacitated theorem on `L₇`. -/
theorem planar_L7_continuous : PlanarL7ContinuousStatement := by
  intro S m hS hbounds hl1 hl2 hl3 hl4 hsum hm6
  by_cases hle : m 2 ≤ m 5
  · exact planar_L7_continuous_le S m hS hbounds hl1 hl2 hl3 hl4 hsum hm6 hle
  · let ms : Fin 7 → Int
      | ⟨0, _⟩ => m 0
      | ⟨1, _⟩ => m 3
      | ⟨2, _⟩ => m 5
      | ⟨3, _⟩ => m 1
      | ⟨4, _⟩ => m 4
      | ⟨5, _⟩ => m 2
      | ⟨6, _⟩ => m 6
    have hbs : ∀ i : Fin 7, 0 ≤ ms i ∧ ms i ≤ 2 * S := by
      intro ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact hbounds 0
      | 1, _ => exact hbounds 3
      | 2, _ => exact hbounds 5
      | 3, _ => exact hbounds 1
      | 4, _ => exact hbounds 4
      | 5, _ => exact hbounds 2
      | 6, _ => exact hbounds 6
    apply interior_swap_L7
    exact planar_L7_continuous_le S ms hS hbs
      (by change m 0 + m 3 + m 5 ≤ 4 * S; omega)
      (by change m 0 + m 1 + m 2 ≤ 4 * S; omega)
      (by change m 0 + m 4 + m 6 ≤ 4 * S; omega)
      (by change m 5 + m 4 + m 2 ≤ 4 * S; omega)
      (by change m 0 + m 3 + m 5 + m 1 + m 4 + m 2 + m 6 > 8 * S; omega)
      (by change m 6 > 0; omega)
      (by change m 5 ≤ m 2; omega)

/-- Exact half-integer capacitated theorem on `L₇` (all 2,133 non-`D` configurations). -/
theorem planar_L7_half_integer : PlanarL7HalfIntegerStatement := by
  intro m hm
  unfold IsHalfIntNonDConfig at hm
  simp only at hm
  rcases hm with ⟨hsum, hl1, hl2, hl3, hl4, hm6⟩
  exact planar_L7_continuous 2 (fun i => ((m i).val : Int)) (by omega)
    (fun i => ⟨by omega, by have := (m i).isLt; omega⟩)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact unrolled sum over `0..4` (shallow recursion for fast kernel + `nanoda_bin` replay). -/
def sum5 (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

/-- Exact count of valid `a6 ∈ {0..4}` for a fixed `(a0..a5)` tuple. -/
def countA6 (a0 a1 a2 a3 a4 a5 : Nat) : Nat :=
  sum5 fun a6 =>
    if a6 > 0 && a0 + a4 + a6 ≤ 8 && a0 + a1 + a2 + a3 + a4 + a5 + a6 > 16 then 1 else 0

/-- Exact count of non-`D` half-integer configurations on `L₇` for a fixed `a0`. -/
def countAtA0 (a0 : Nat) : Nat :=
  sum5 fun a1 =>
    sum5 fun a2 =>
      if a0 + a1 + a2 > 8 then 0 else
      sum5 fun a3 =>
        sum5 fun a4 =>
          sum5 fun a5 =>
            if a0 + a3 + a5 > 8 || a2 + a4 + a5 > 8 then 0
            else countA6 a0 a1 a2 a3 a4 a5

/-- Exact count of non-`D` half-integer configurations on `L₇` (Section 4.1). -/
def countHalfIntNonDConfigs : Nat :=
  sum5 countAtA0

private theorem countAtA0_0 : countAtA0 0 = 574 := by decide
private theorem countAtA0_1 : countAtA0 1 = 751 := by decide
private theorem countAtA0_2 : countAtA0 2 = 590 := by decide
private theorem countAtA0_3 : countAtA0 3 = 218 := by decide
private theorem countAtA0_4 : countAtA0 4 = 0 := by decide

theorem planar_L7_nonD_count : countHalfIntNonDConfigs = 2133 := by
  rw [countHalfIntNonDConfigs, sum5, countAtA0_0, countAtA0_1, countAtA0_2, countAtA0_3, countAtA0_4]

/-! ### Discrete Geometric Core of Section 3 (Lemma 3.1) -/

theorem hollow_polygon_chord_classification :
    ∀ l h : Nat, l ≥ 2 → h ≥ 2 → l * (h - 1) ≤ h → l = 2 ∧ h = 2 := by
  intro l h hl hh hle
  have h1 : 2 * (h - 1) ≤ l * (h - 1) := Nat.mul_le_mul_right (h - 1) hl
  have hh2 : h = 2 := by omega
  subst hh2
  exact ⟨by omega, rfl⟩

theorem five_lattice_points_midpoint_pigeonhole :
    ∀ p : Fin 5 → Pt2, ∃ i j : Fin 5, i ≠ j ∧
      2 ∣ ((p i).1 - (p j).1) ∧ 2 ∣ ((p i).2 - (p j).2) := by
  intro p
  let par (k : Fin 5) : Nat := ((p k).1 % 2).toNat * 2 + ((p k).2 % 2).toNat
  have hpar_lt : ∀ k : Fin 5, par k < 4 := by
    intro k
    dsimp [par]
    have h1 : 0 ≤ (p k).1 % 2 ∧ (p k).1 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have h2 : 0 ≤ (p k).2 % 2 ∧ (p k).2 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    omega
  have hmatch : ∀ i j : Fin 5, par i = par j →
      2 ∣ ((p i).1 - (p j).1) ∧ 2 ∣ ((p i).2 - (p j).2) := by
    intro i j hij
    dsimp [par] at hij
    have h1i : 0 ≤ (p i).1 % 2 ∧ (p i).1 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have h2i : 0 ≤ (p i).2 % 2 ∧ (p i).2 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have h1j : 0 ≤ (p j).1 % 2 ∧ (p j).1 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have h2j : 0 ≤ (p j).2 % 2 ∧ (p j).2 % 2 < 2 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hx : (p i).1 % 2 = (p j).1 % 2 := by omega
    have hy : (p i).2 % 2 = (p j).2 % 2 := by omega
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
  have h0 := hpar_lt 0; have h1 := hpar_lt 1; have h2 := hpar_lt 2
  have h3 := hpar_lt 3; have h4 := hpar_lt 4
  by_cases h01 : par 0 = par 1
  · exact ⟨0, 1, (by intro h; cases h), hmatch _ _ h01⟩
  by_cases h02 : par 0 = par 2
  · exact ⟨0, 2, (by intro h; cases h), hmatch _ _ h02⟩
  by_cases h03 : par 0 = par 3
  · exact ⟨0, 3, (by intro h; cases h), hmatch _ _ h03⟩
  by_cases h04 : par 0 = par 4
  · exact ⟨0, 4, (by intro h; cases h), hmatch _ _ h04⟩
  by_cases h12 : par 1 = par 2
  · exact ⟨1, 2, (by intro h; cases h), hmatch _ _ h12⟩
  by_cases h13 : par 1 = par 3
  · exact ⟨1, 3, (by intro h; cases h), hmatch _ _ h13⟩
  by_cases h14 : par 1 = par 4
  · exact ⟨1, 4, (by intro h; cases h), hmatch _ _ h14⟩
  by_cases h23 : par 2 = par 3
  · exact ⟨2, 3, (by intro h; cases h), hmatch _ _ h23⟩
  by_cases h24 : par 2 = par 4
  · exact ⟨2, 4, (by intro h; cases h), hmatch _ _ h24⟩
  by_cases h34 : par 3 = par 4
  · exact ⟨3, 4, (by intro h; cases h), hmatch _ _ h34⟩
  omega

theorem width_one_planar_mass_bound :
    ∀ S m0 m1 : Int, m0 ≤ 4 * S → m1 ≤ 4 * S → m0 + m1 ≤ 8 * S := by
  intro S m0 m1 h0 h1; omega

theorem marker_replacement_strict_increase :
    ∀ (S : Int) (ds : List Int), ds ≠ [] → (∀ d ∈ ds, d < S) →
      sumInt ds < (ds.length : Int) * S := by
  intro S ds
  induction ds with
  | nil => intro h; exact absurd rfl h
  | cons d tl ih =>
    intro _ hall
    have hd : d < S := hall d (List.mem_cons_self ..)
    cases tl with
    | nil =>
      simp only [sumInt, List.length]
      omega
    | cons d2 tl2 =>
      have htl := ih (by simp) (fun x hx => hall x (List.mem_cons_of_mem d hx))
      simp only [sumInt, List.length] at htl ⊢
      have hcast : ((tl2.length + 1 + 1 : Nat) : Int) * S =
          S + ((tl2.length + 1 : Nat) : Int) * S := by
        have h1 : ((tl2.length + 1 + 1 : Nat) : Int) = 1 + ((tl2.length + 1 : Nat) : Int) := by omega
        rw [h1, Int.add_mul, Int.one_mul]
      omega

/-- Complete discrete geometric core of Section 3 (Lemma 3.1 & Theorem 4). -/
theorem planar_discrete_core : PlanarDiscreteCoreStatement :=
  ⟨hollow_polygon_chord_classification,
   five_lattice_points_midpoint_pigeonhole,
   width_one_planar_mass_bound,
   marker_replacement_strict_increase⟩

end EGZ3D.PlanarCapacitated
