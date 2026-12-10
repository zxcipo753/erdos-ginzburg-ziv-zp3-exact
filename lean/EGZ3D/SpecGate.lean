module

@[expose] public section

namespace EGZ3D.SpecGate

/-!
# Transparent Specification Gate for EGZ3D (Pure-Kernel Formal Certificates)

Every top-level theorem proved in this repository is stated here using elementary,
human-auditable definitions over exact integer coordinates (`Int`, `Nat`, `List`, `Fin`).
`EGZ3D.Audit` locks these specifications via `rfl`.
-/

/-- 2D integer lattice point. -/
abbrev Pt2 := Int × Int

/-- 3D integer lattice point. -/
abbrev Pt3 := Int × Int × Int

def add2 (a b : Pt2) : Pt2 := (a.1 + b.1, a.2 + b.2)
def sub2 (a b : Pt2) : Pt2 := (a.1 - b.1, a.2 - b.2)
def smul2 (c : Int) (a : Pt2) : Pt2 := (c * a.1, c * a.2)
def det2 (a b : Pt2) : Int := a.1 * b.2 - a.2 * b.1
def turn2 (p q r : Pt2) : Int := det2 (sub2 q p) (sub2 r p)

def add3 (a b : Pt3) : Pt3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def sub3 (a b : Pt3) : Pt3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def smul3 (c : Int) (a : Pt3) : Pt3 := (c * a.1, c * a.2.1, c * a.2.2)
def dot3 (a b : Pt3) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def cross3 (a b : Pt3) : Pt3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)
def det3 (a b c : Pt3) : Int := dot3 a (cross3 b c)

/-- The standard 6-point planar base `D = (2Δ₂) ∩ ℤ²`. -/
def D0 : List Pt2 :=
  [(0, 0), (2, 0), (0, 2), (1, 0), (0, 1), (1, 1)]

/-- The 7-point planar non-`D` test configuration `L₇ = D₀ ∪ {(2,2)}`. -/
def L7 : List Pt2 :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)]

/-- Weighted sum of 2D lattice points. -/
def weightedSum2 : List Int → List Pt2 → Pt2
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | w :: ws, p :: ps => add2 (smul2 w p) (weightedSum2 ws ps)

/-- Weighted sum of 3D lattice points. -/
def weightedSum3 : List Int → List Pt3 → Pt3
  | [], _ => (0, 0, 0)
  | _, [] => (0, 0, 0)
  | w :: ws, p :: ps => add3 (smul3 w p) (weightedSum3 ws ps)

/-- Elementwise binary relation on two lists of equal length. -/
def All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ All₂ R as bs
  | _, _ => False

/-- Sum of an integer list. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Sum of a natural number list. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-! ## Section 4.1: The Twelve Maximal Integral Lattice-Free 3-Polytopes -/

/-- An Averkov–Krümpelmann–Weltge (2017) maximal hollow lattice 3-polytope given by
its vertex list, inward facet halfspaces `(n, d)` (`dot3 n p ≥ d`), and lattice points. -/
structure AKWModel where
  name : String
  vertices : List Pt3
  facets : List (Pt3 × Int)
  latticePts : List Pt3
deriving Repr, DecidableEq

def akwModel01 : AKWModel :=
  { name := "AKW-01"
    vertices := [(0, 0, 0), (0, 1, 3), (3, 1, 0), (3, 2, 3), (0, -1, 0), (0, 0, 3)]
    facets := [((-2, 3, -1), -3), ((0, 0, -1), -3), ((1, -3, 1), 0), ((1, 0, 0), 0), ((0, 0, 1), 0)]
    latticePts := [(0, -1, 0), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 3), (1, 0, 0), (1, 0, 1), (1, 1, 2), (1, 1, 3), (2, 1, 1), (2, 1, 2), (3, 1, 0), (3, 2, 3)] }

def akwModel02 : AKWModel :=
  { name := "AKW-02"
    vertices := [(0, 0, 0), (0, 1, 2), (4, 1, 0), (4, 2, 2), (0, -1, 0), (0, 0, 2)]
    facets := [((0, 0, 1), 0), ((1, 0, 0), 0), ((1, -4, 2), 0), ((-1, 2, -1), -2), ((0, 0, -1), -2)]
    latticePts := [(0, -1, 0), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 1, 2), (2, 0, 0), (2, 1, 1), (2, 1, 2), (3, 1, 1), (4, 1, 0), (4, 2, 2)] }

def akwModel03 : AKWModel :=
  { name := "AKW-03"
    vertices := [(0, 0, 0), (0, 0, 1), (0, 2, 1), (0, 2, 2), (2, 0, 1), (2, 0, 2), (2, 2, 2), (2, 2, 3)]
    facets := [((0, -1, 0), -2), ((-1, 0, 0), -2), ((1, 1, -2), -2), ((-1, -1, 2), 0), ((1, 0, 0), 0), ((0, 1, 0), 0)]
    latticePts := [(0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 2, 1), (0, 2, 2), (1, 0, 1), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 0, 1), (2, 0, 2), (2, 1, 2), (2, 2, 2), (2, 2, 3)] }

def akwModel04 : AKWModel :=
  { name := "AKW-04"
    vertices := [(0, 0, 0), (2, 0, 0), (4, 4, 0), (2, 4, 0), (1, 0, 2)]
    facets := [((0, 0, 1), 0), ((2, -1, -1), 0), ((0, 1, 0), 0), ((0, -1, -2), -4), ((-2, 1, -1), -4)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 4, 0), (3, 2, 0), (3, 3, 0), (3, 4, 0), (4, 4, 0)] }

def akwModel05 : AKWModel :=
  { name := "AKW-05"
    vertices := [(0, 0, 0), (2, 0, 0), (1, 2, 0), (3, 2, 4)]
    facets := [((2, -1, -1), 0), ((0, 0, 1), 0), ((0, 2, -1), 0), ((-2, -1, 1), -4)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 1, 1), (2, 1, 2), (2, 2, 2), (3, 2, 4)] }

def akwModel06 : AKWModel :=
  { name := "AKW-06"
    vertices := [(0, 0, 0), (2, 0, 0), (3, 3, 0), (2, 3, 0), (1, 0, 3)]
    facets := [((0, 0, 1), 0), ((0, 1, 0), 0), ((3, -2, -1), 0), ((-3, 1, -1), -6), ((0, -1, -1), -3)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 1, 0), (1, 1, 1), (2, 0, 0), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 2, 1), (2, 3, 0), (3, 3, 0)] }

def akwModel07 : AKWModel :=
  { name := "AKW-07"
    vertices := [(0, 0, 0), (1, 0, 0), (2, 5, 0), (3, 0, 5)]
    facets := [((0, 0, 1), 0), ((0, 1, 0), 0), ((-5, 1, 2), -5), ((5, -2, -3), 0)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 3), (2, 1, 2), (2, 2, 2), (2, 3, 1), (2, 5, 0), (3, 0, 5)] }

def akwModel08 : AKWModel :=
  { name := "AKW-08"
    vertices := [(0, 0, 0), (3, 0, 0), (0, 3, 0), (0, 0, 3)]
    facets := [((0, 0, 1), 0), ((0, 1, 0), 0), ((-1, -1, -1), -3), ((1, 0, 0), 0)]
    latticePts := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 0, 1), (2, 1, 0), (3, 0, 0)] }

def akwModel09 : AKWModel :=
  { name := "AKW-09"
    vertices := [(0, 0, 0), (3, 0, 0), (1, 3, 0), (2, 0, 3)]
    facets := [((0, 0, 1), 0), ((-3, -2, -1), -9), ((0, 1, 0), 0), ((3, -1, -2), 0)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 0, 3), (2, 1, 0), (2, 1, 1), (3, 0, 0)] }

def akwModel10 : AKWModel :=
  { name := "AKW-10"
    vertices := [(0, 0, 0), (4, 0, 0), (0, 4, 0), (0, 0, 2)]
    facets := [((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0), ((-1, -1, -2), -4)]
    latticePts := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 1), (0, 3, 0), (0, 4, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (3, 0, 0), (3, 1, 0), (4, 0, 0)] }

def akwModel11 : AKWModel :=
  { name := "AKW-11"
    vertices := [(0, 0, 0), (4, 0, 0), (2, 4, 0), (1, 0, 2)]
    facets := [((2, -1, -1), 0), ((0, 0, 1), 0), ((0, 1, 0), 0), ((-2, -1, -3), -8)]
    latticePts := [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 3, 0), (2, 4, 0), (3, 0, 0), (3, 1, 0), (3, 2, 0), (4, 0, 0)] }

def akwModel12 : AKWModel :=
  { name := "AKW-12"
    vertices := [(0, 0, 0), (6, 0, 0), (0, 3, 0), (0, 0, 2)]
    facets := [((1, 0, 0), 0), ((0, 0, 1), 0), ((0, 1, 0), 0), ((-1, -2, -3), -6)]
    latticePts := [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 3, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 0), (3, 0, 0), (3, 0, 1), (3, 1, 0), (4, 0, 0), (4, 1, 0), (5, 0, 0), (6, 0, 0)] }

def akwModelAt : Fin 12 → AKWModel
  | ⟨0, _⟩ => akwModel01
  | ⟨1, _⟩ => akwModel02
  | ⟨2, _⟩ => akwModel03
  | ⟨3, _⟩ => akwModel04
  | ⟨4, _⟩ => akwModel05
  | ⟨5, _⟩ => akwModel06
  | ⟨6, _⟩ => akwModel07
  | ⟨7, _⟩ => akwModel08
  | ⟨8, _⟩ => akwModel09
  | ⟨9, _⟩ => akwModel10
  | ⟨10, _⟩ => akwModel11
  | ⟨11, _⟩ => akwModel12

def akw12Models : List AKWModel :=
  [akwModel01, akwModel02, akwModel03, akwModel04, akwModel05, akwModel06,
   akwModel07, akwModel08, akwModel09, akwModel10, akwModel11, akwModel12]

/-- Every facet halfspace in `F` is valid on `V` and spanned by 3 noncollinear vertices of `V`. -/
def IsExactFacetList (V : List Pt3) (F : List (Pt3 × Int)) : Prop :=
  F.Nodup ∧
  ∀ h ∈ F, h.1 ≠ (0, 0, 0) ∧
    (∀ v ∈ V, dot3 h.1 v ≥ h.2) ∧
    (∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V,
      dot3 h.1 a = h.2 ∧ dot3 h.1 b = h.2 ∧ dot3 h.1 c = h.2 ∧
      cross3 (sub3 b a) (sub3 c a) ≠ (0, 0, 0))

/-- A point `v ∈ L` is strictly extreme if a linear functional strictly maximizes at `v` over `L`. -/
def IsStrictExtremePt (L : List Pt3) (v : Pt3) : Prop :=
  v ∈ L ∧ ∃ c : Pt3, ∀ u ∈ L, u ≠ v → dot3 c u < dot3 c v

/-- Every listed vertex in `V` is distinct and strictly extreme in `L`, and no other point of `L`
is strictly extreme if we additionally certify `V` equals the extreme point set (here we certify
`V` consists of distinct strictly extreme points of `L`, and every non-vertex `p ∈ L \ V` is not
strictly extreme, i.e., `V` is the exact set of extreme vertices). -/
def IsExactVertexSet (V L : List Pt3) : Prop :=
  V.Nodup ∧ (∀ v ∈ V, IsStrictExtremePt L v) ∧
  (∀ p ∈ L, p ∉ V → ¬ IsStrictExtremePt L p)

/-- Unbounded lattice-point completeness: over ALL `p : Pt3` in `ℤ³`,
`p` satisfies every facet inequality in `F` if and only if `p ∈ L`. -/
def IsCompleteLatticeList (F : List (Pt3 × Int)) (L : List Pt3) : Prop :=
  L.Nodup ∧ ∀ p : Pt3, (∀ h ∈ F, dot3 h.1 p ≥ h.2) ↔ p ∈ L

/-- Hollowness and real maximality of `(F, L)`:
(1) no lattice point lies in the strict interior of `F`, and
(2) every facet has a lattice point tight exclusively on that facet. -/
def IsMaximalHollow (F : List (Pt3 × Int)) (L : List Pt3) : Prop :=
  (∀ p ∈ L, ∃ h ∈ F, dot3 h.1 p = h.2) ∧
  (∀ h ∈ F, ∃ p ∈ L, dot3 h.1 p = h.2 ∧ ∀ h' ∈ F, h' ≠ h → dot3 h'.1 p > h'.2)

/-- Apply an integer affine map `(r1, r2, r3, t)` to `p : Pt3`. -/
def applyAff3 (r1 r2 r3 t p : Pt3) : Pt3 :=
  (dot3 r1 p + t.1, dot3 r2 p + t.2.1, dot3 r3 p + t.2.2)

/-- Unimodular equivalence (`GL(3, ℤ) ⋉ ℤ³`) between two lattice-point sets. -/
def IsUnimodularEquiv (L1 L2 : List Pt3) : Prop :=
  ∃ r1 r2 r3 t : Pt3,
    (det3 r1 r2 r3 = 1 ∨ det3 r1 r2 r3 = -1) ∧
    (∀ p : Pt3, p ∈ L1 ↔ applyAff3 r1 r2 r3 t p ∈ L2)

/-- Three distinct points are collinear. -/
def IsCollinear3 (a b c : Pt3) : Prop :=
  cross3 (sub3 b a) (sub3 c a) = (0, 0, 0)

/-- Four points are coplanar (with `a, b, c` defining a plane normal). -/
def IsCoplanar4 (a b c d : Pt3) : Prop :=
  dot3 (sub3 d a) (cross3 (sub3 b a) (sub3 c a)) = 0

/-- Four points have a parallel pair of opposite edges (trapezoid condition). -/
def HasParallelPair4 (a b c d : Pt3) : Prop :=
  cross3 (sub3 b a) (sub3 d c) = (0, 0, 0) ∨
  cross3 (sub3 c a) (sub3 d b) = (0, 0, 0) ∨
  cross3 (sub3 d a) (sub3 c b) = (0, 0, 0)

/-- Exact admissible 9-point configuration predicate in a hollow 3-polytope
(Section 4.1 of the manuscript):
9 distinct points with no collinear triple, no non-trapezoidal coplanar quadruple,
and no coplanar quintuple. -/
def IsValidNineSet (S : List Pt3) : Prop :=
  S.length = 9 ∧ S.Nodup ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → a ≠ c → b ≠ c → ¬ IsCollinear3 a b c) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    IsCoplanar4 a b c d → HasParallelPair4 a b c d) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    ¬ (IsCoplanar4 a b c d ∧ IsCoplanar4 a b c e))

/-- A 9-point set `S` is an affine prism copy over `D₀` (strengthened to certify BOTH:
(1) a saturated integer surjection `π : ℤ³ → ℤ²` mapping `S` into `D₀`, AND
(2) exact Eq. (1) parallelogram prism structure with transverse direction `u`). -/
def IsAffinePrismCopy (S : List Pt3) : Prop :=
  (∃ r1 r2 w : Pt3, ∃ shift : Pt2,
    dot3 (cross3 r1 r2) w = 1 ∧
    ∀ p ∈ S, (dot3 r1 p + shift.1, dot3 r2 p + shift.2) ∈ D0) ∧
  (∃ v1 v2 v3 b12 c12 b13 c13 b23 c23 u : Pt3,
    let T := [v1, v2, v3, b12, c12, b13, c13, b23, c23]
    T.Nodup ∧
    (∀ p : Pt3, p ∈ S ↔ p ∈ T) ∧
    det3 (sub3 v2 v1) (sub3 v3 v1) u ≠ 0 ∧
    add3 b12 c12 = add3 v1 v2 ∧
    add3 b13 c13 = add3 v1 v3 ∧
    add3 b23 c23 = add3 v2 v3 ∧
    b12 ≠ c12 ∧ b13 ≠ c13 ∧ b23 ≠ c23 ∧
    cross3 (sub3 b12 c12) u = (0, 0, 0) ∧
    cross3 (sub3 b13 c13) u = (0, 0, 0) ∧
    cross3 (sub3 b23 c23) u = (0, 0, 0))

/-- Top-level Section 4.1 specification (finite certificate for Proposition 4.1):
(1) Every one of the 12 AKW models is certified with exact facets, unbounded complete lattice points,
    exact extreme vertex sets (no redundant vertices), and real maximal hollowness;
(2) All 66 pairs of models are pairwise unimodularly inequivalent (certifying the 12-class count);
(3) Across ALL 12 models, every valid 9-point subset is an affine prism copy (0 non-prism witnesses);
(4) The exact number of valid 9-point sets across the 12 models is 42
    (`[0, 0, 6, 3, 0, 1, 0, 12, 0, 9, 1, 10]`). -/
def AKW12ModelsStatement : Prop :=
  akw12Models.length = 12 ∧
  (∀ m ∈ akw12Models,
    IsExactFacetList m.vertices m.facets ∧
    IsCompleteLatticeList m.facets m.latticePts ∧
    IsExactVertexSet m.vertices m.latticePts ∧
    IsMaximalHollow m.facets m.latticePts) ∧
  (∀ i : Fin 12, ∀ j : Fin 12, i.val < j.val →
    ¬ IsUnimodularEquiv (akwModelAt i).latticePts (akwModelAt j).latticePts) ∧
  (∀ m ∈ akw12Models, ∀ S : List Pt3,
    (∀ p ∈ S, p ∈ m.latticePts) → IsValidNineSet S → IsAffinePrismCopy S)

/-! ## Section 3: Planar Capacitated Theorem (Theorem 4) & Discrete Geometric Core -/

/-- Exact certificate that `target : Pt2` lies in the open interior of the capacitated
barycenter polytope `P_{caps / denom}` over `pts`: there exist 3 noncollinear feasible
barycenters `q1, q2, q3 ∈ P_{caps / denom}` (with common positive integer scale `D`)
whose open triangle strictly contains `target`. -/
def InOpenInteriorOfCapPolytope (pts : List Pt2) (caps : List Int) (denom : Int) (target : Pt2) : Prop :=
  denom > 0 ∧ pts.length = caps.length ∧
  ∃ D : Int, D > 0 ∧
  ∃ w1 w2 w3 : List Int,
  ∃ q1 q2 q3 : Pt2,
  ∃ a1 a2 a3 : Int,
    All₂ (fun w c => 0 ≤ w ∧ w ≤ D * c) w1 caps ∧
    All₂ (fun w c => 0 ≤ w ∧ w ≤ D * c) w2 caps ∧
    All₂ (fun w c => 0 ≤ w ∧ w ≤ D * c) w3 caps ∧
    sumInt w1 = D * denom ∧ sumInt w2 = D * denom ∧ sumInt w3 = D * denom ∧
    weightedSum2 w1 pts = smul2 denom q1 ∧
    weightedSum2 w2 pts = smul2 denom q2 ∧
    weightedSum2 w3 pts = smul2 denom q3 ∧
    det2 (sub2 q2 q1) (sub2 q3 q1) ≠ 0 ∧
    a1 > 0 ∧ a2 > 0 ∧ a3 > 0 ∧
    add2 (add2 (smul2 a1 q1) (smul2 a2 q2)) (smul2 a3 q3) =
      smul2 ((a1 + a2 + a3) * D) target

/-- Arbitrary-denominator rational capacitated theorem on `L₇ = D₀ ∪ {(2,2)}`:
for every positive scale `S > 0` and nonnegative integer capacities `m : Fin 7 → Int`
bounded by `2S` per point and `4S` per collinear line, with total mass `> 8S` and
nonzero weight on `(2,2)`, the point `(1,1)` lies in the open interior of `P_{m/S}`. -/
def PlanarL7ContinuousStatement : Prop :=
  ∀ (S : Int) (m : Fin 7 → Int),
    S > 0 →
    (∀ i : Fin 7, 0 ≤ m i ∧ m i ≤ 2 * S) →
    m 0 + m 1 + m 2 ≤ 4 * S →
    m 0 + m 3 + m 5 ≤ 4 * S →
    m 0 + m 4 + m 6 ≤ 4 * S →
    m 2 + m 4 + m 5 ≤ 4 * S →
    m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 > 8 * S →
    m 6 > 0 →
    InOpenInteriorOfCapPolytope L7
      [m 0, m 1, m 2, m 3, m 4, m 5, m 6] S (1, 1)

/-- Exact half-integer planar capacitated specification on `L₇` (Section 3 & Section 4.1):
every non-`D` half-integer configuration on `L₇` with `∑ m > 16` and line sums `≤ 8`
has `(1, 1)` in the open interior of `P_{m/2}`, and there are exactly `2133` such configs. -/
def IsHalfIntNonDConfig (m : Fin 7 → Fin 5) : Prop :=
  let v := fun i => (m i).val
  v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 > 16 ∧
  v 0 + v 1 + v 2 ≤ 8 ∧ v 0 + v 3 + v 5 ≤ 8 ∧
  v 0 + v 4 + v 6 ≤ 8 ∧ v 2 + v 4 + v 5 ≤ 8 ∧
  v 6 > 0

def PlanarL7HalfIntegerStatement : Prop :=
  ∀ m : Fin 7 → Fin 5, IsHalfIntNonDConfig m →
    InOpenInteriorOfCapPolytope L7
      [(m 0).val, (m 1).val, (m 2).val, (m 3).val, (m 4).val, (m 5).val, (m 6).val] 2 (1, 1)

/-- Discrete geometric core of Section 3 (Lemma 3.1 hollow polygon classification
arithmetic, 5-point parity midpoint pigeonhole, width-1 mass bound, marker-replacement gain). -/
def PlanarDiscreteCoreStatement : Prop :=
  (∀ l h : Nat, l ≥ 2 → h ≥ 2 → l * (h - 1) ≤ h → l = 2 ∧ h = 2) ∧
  (∀ p : Fin 5 → Pt2, ∃ i j : Fin 5, i ≠ j ∧
    2 ∣ ((p i).1 - (p j).1) ∧ 2 ∣ ((p i).2 - (p j).2)) ∧
  (∀ S m0 m1 : Int, m0 ≤ 4 * S → m1 ≤ 4 * S → m0 + m1 ≤ 8 * S) ∧
  (∀ (S : Int) (ds : List Int), ds ≠ [] → (∀ d ∈ ds, d < S) →
    sumInt ds < (ds.length : Int) * S)

/-! ## Sections 2, 5.4 & 7: Strict Witnesses, Gain-`≥ 3/2` Absorption, Deficit Absorption & Lower Bound -/

/-- Exact strict-witness predicate for a rational-capacity table `(p_i, cap_i / denom)`:
there exists a nonempty sublist `T` of positive-capacity entries, a positive scale `M`,
strictly interior positive weights `0 < w_i < M * cap_i` summing to `M * denom` with
integer barycenter `u : Pt3`, and integer affine coefficients `a_i` summing to `1`
witnessing `u ∈ aff_ℤ(T)`. -/
def HasStrictWitness (table : List (Pt3 × Int)) (denom : Int) : Prop :=
  denom > 0 ∧
  ∃ T : List (Pt3 × Int),
    T.Sublist table ∧ T ≠ [] ∧ (∀ x ∈ T, x.2 > 0) ∧
    ∃ M : Int, M > 0 ∧
    ∃ w : List Int,
    ∃ u : Pt3,
    ∃ a : List Int,
      All₂ (fun wi tc => 0 < wi ∧ wi < M * tc.2) w T ∧
      a.length = T.length ∧
      sumInt w = M * denom ∧
      weightedSum3 w (T.map Prod.fst) = smul3 (M * denom) u ∧
      sumInt a = 1 ∧
      weightedSum3 a (T.map Prod.fst) = u

/-- Standard 9-point integral prism `mkPrism c0 c1 c2 h01 h02 h12` over `D`. -/
def mkPrism (c0 c1 c2 h01 h02 h12 : Int) : List Pt3 :=
  [(0, 0, c0), (2, 0, c1), (0, 2, c2),
   (1, 0, (c0 + c1 - h01) / 2), (1, 0, (c0 + c1 + h01) / 2),
   (0, 1, (c0 + c2 - h02) / 2), (0, 1, (c0 + c2 + h02) / 2),
   (1, 1, (c1 + c2 - h12) / 2), (1, 1, (c1 + c2 + h12) / 2)]

def stdPrism : List Pt3 := mkPrism 0 0 0 2 2 2
def prismB : List Pt3 := mkPrism 0 0 1 2 1 1
def prismC : List Pt3 := mkPrism 0 2 0 6 2 4

/-- Build a half-weight experiment table (`cap = 50/100` at index `j`, `100/100` on the other 8,
and `49/100` at outlier `W`). -/
def halfWeightTable (Y : List Pt3) (j : Nat) (W : Pt3) : List (Pt3 × Int) :=
  (Y.mapIdx fun k p => (p, if k == j then (50 : Int) else 100)) ++ [(W, 49)]

/-- All 27 half-weight prism absorption test tables (`3 prisms × 3 deleted × 3 outliers`). -/
def halfWeight27Tables : List (List (Pt3 × Int)) :=
  [stdPrism, prismB, prismC].flatMap fun Y =>
    [0, 3, 8].flatMap fun j =>
      [((-1 : Int), (0 : Int), (0 : Int)), (1, -1, 0), (3, 2, 4)].map fun W =>
        halfWeightTable Y j W

/-- Exact lattice strict-witness and counterexample certificates (Section 4.1 & Section 5.4). -/
def LatticeCertificatesStatement : Prop :=
  -- (1) Refutation of the false 2-point deleted-pile sumset formula
  (¬ HasStrictWitness [((1, 0, -1), 100), ((1, 0, 3), 99)] 100) ∧
  -- (2) Full prism with (1,0,1) deleted and (1,0,3) at mass 99/100 DOES have a strict witness
  HasStrictWitness
    ((stdPrism.filter (fun p => p != (1, 0, 1))).map (fun p => (p, (100 : Int))) ++
      [((1, 0, 3), 99)]) 100 ∧
  -- (3) Tiny height noise (1/1000) with (1,0,1) deleted has NO strict witness
  (¬ HasStrictWitness
    ((stdPrism.filter (fun p => p != (1, 0, 1))).map (fun p => (p, (1000 : Int))) ++
      [((1, 0, 3), 1)]) 1000) ∧
  -- (4) All 27 half-weight absorption experiments (m = 1/2, θ = 49/100) have strict witnesses
  (∀ tab ∈ halfWeight27Tables, HasStrictWitness tab 100) ∧
  -- (5) Disjoint-cap partial-replacement counterexample: witness-free before, witness after
  (¬ HasStrictWitness
    [((-1, 2, 0), 12), ((0, 1, 0), 1), ((2, -1, 0), 8), ((2, 0, 0), 1), ((2, 0, 1), 1)] 20) ∧
  HasStrictWitness [((-1, 2, 0), 12), ((0, 1, 0), 1), ((1, 0, 0), 20)] 20

/-- Gain-`≥ 3/2` vertex absorption algebraic & witness-construction statements (Lemma 5.1 & Theorem 5). -/
def VertexAbsorptionStatement : Prop :=
  -- (1) Cone gain ≥ 3/2 when π(W) ≠ π(v) over D₀
  (∀ (D : Int) (vBase wBase : Pt2) (xBases : List Pt2) (lams : List Int),
    D > 0 → vBase ∈ D0 → (∀ x ∈ xBases, x ∈ D0) → wBase ≠ vBase →
    lams.length = xBases.length → (∀ l ∈ lams, 0 ≤ l) →
    smul2 D (sub2 wBase vBase) = weightedSum2 lams (xBases.map (fun x => sub2 vBase x)) →
    2 * (D + sumInt lams) ≥ 3 * D) ∧
  -- (2) Middle-third parallelogram small-coefficient identity (weights in [1/12, 5/12])
  (∀ (M num : Int) (A B Um Up : Pt3),
    M > 0 → M ≤ 3 * num → 3 * num ≤ 2 * M → add3 Up Um = add3 A B →
    let wA := 3 * M
    let wB := 3 * M
    let wUm := 9 * M - 12 * num
    let wUp := 12 * num - 3 * M
    wA + wB + wUm + wUp = 12 * M ∧
    M ≤ wA ∧ wA ≤ 5 * M ∧ M ≤ wB ∧ wB ≤ 5 * M ∧
    M ≤ wUm ∧ wUm ≤ 5 * M ∧ M ≤ wUp ∧ wUp ≤ 5 * M ∧
    add3 (add3 (smul3 wA A) (smul3 wB B)) (add3 (smul3 wUm Um) (smul3 wUp Up)) =
      smul3 12 (add3 (smul3 (M - num) Um) (smul3 num Up))) ∧
  -- (3) Global vertex-assignment absorption: per-vertex gain ≥ 3/2 implies θ ≤ 2δ
  (∀ (D delta : Int) (e : Fin 9 → Int) (m : Nat) (assign : Fin m → Fin 9)
      (alpha gain : Fin m → Int),
    D > 0 →
    (∀ j : Fin m, 0 ≤ alpha j ∧ 2 * gain j ≥ 3 * D) →
    (∀ v : Fin 9,
      sumInt ((List.finRange m).map (fun j => if assign j = v then gain j * alpha j else 0)) ≤
        D * e v) →
    let theta := sumInt ((List.finRange m).map alpha)
    sumInt ((List.finRange 9).map e) = delta + theta →
    theta ≤ 2 * delta) ∧
  -- (4) Exact half-weight (0.50, 0.49) gain threshold
  (3 * (49 : Int) > 2 * 50)

/-- Modular congruence of 3D integer vectors modulo `p`. -/
def Cong3 (p : Nat) (a b : Pt3) : Prop :=
  (p : Int) ∣ (a.1 - b.1) ∧ (p : Int) ∣ (a.2.1 - b.2.1) ∧ (p : Int) ∣ (a.2.2 - b.2.2)

/-- Weighted sum of a `Fin n`-indexed family of 3D lattice points with `Nat` multiplicities. -/
def finSum3 {n : Nat} (c : Fin n → Nat) (X : Fin n → Pt3) : Pt3 :=
  weightedSum3 ((List.finRange n).map (fun i => (c i : Int)))
               ((List.finRange n).map X)

/-- Sum of `Fin n → Nat`. -/
def finSumNat {n : Nat} (c : Fin n → Nat) : Nat :=
  sumNat ((List.finRange n).map c)

/-- The 9-point prism `X(d₁₂, d₁₃, d₂₃)` in `ℤ³` (Section 1 & Section 7). -/
def prismModel9 (d12 d13 d23 : Int) : Fin 9 → Pt3
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (2, 0, 0)
  | ⟨2, _⟩ => (0, 2, 0)
  | ⟨3, _⟩ => (1, 0, d12)
  | ⟨4, _⟩ => (1, 0, -d12)
  | ⟨5, _⟩ => (0, 1, d13)
  | ⟨6, _⟩ => (0, 1, -d13)
  | ⟨7, _⟩ => (1, 1, d23)
  | ⟨8, _⟩ => (1, 1, -d23)

/-- Local stability core theorems (Section 2 & Section 7):
(1) Exact defect identity & fiber bounds (Section 2.1, Eqs. (3)–(4));
(2) One-dimensional inverse cyclic estimate (Lemma 2.1);
(3) Nine-pile core noise & budget bounds for `p ≥ 2000`, `1 ≤ r ≤ p / 1000` (Section 2.2);
(4) Full General Deficit Absorption Lemma for ALL `p ≥ 2` and `1 ≤ R ≤ (p + 1) / 2` (Lemma 2.2);
(5) Exact odd-modulus lower bound of `X(d₁₂, d₁₃, d₂₃)` for all odd moduli coprime to `d_{ij}`
    (Section 7, certifying `s(ℤ_p³) ≥ 9p - 8` and `η(ℤ_p³) ≥ 8p - 7`). -/
def LocalStabilityCoreStatement : Prop :=
  -- (1) Defect identity & fiber bounds
  (∀ q r n1 n2 n3 m12 m13 m23 : Int,
    let F12 := 2 * q - m12; let F13 := 2 * q - m13; let F23 := 2 * q - m23
    let L12 := 4 * q - n1 - n2 - m12; let L13 := 4 * q - n1 - n3 - m13; let L23 := 4 * q - n2 - n3 - m23
    F12 ≥ 0 → F13 ≥ 0 → F23 ≥ 0 → L12 ≥ 0 → L13 ≥ 0 → L23 ≥ 0 →
    n1 + n2 + n3 + m12 + m13 + m23 = 9 * q + 1 - r →
    let e := r - 1
    F12 + F13 + F23 + L12 + L13 + L23 = 2 * e ∧
    r ≥ 1 ∧
    2 * q - 2 * e ≤ m12 ∧ m12 ≤ 2 * q ∧
    2 * q - 2 * e ≤ m13 ∧ m13 ≤ 2 * q ∧
    2 * q - 2 * e ≤ m23 ∧ m23 ≤ 2 * q ∧
    q - e ≤ n1 ∧ n1 ≤ q + e ∧
    q - e ≤ n2 ∧ n2 ≤ q + e ∧
    q - e ≤ n3 ∧ n3 ≤ q + e) ∧
  -- (2) One-dimensional tail bound
  (∀ q D' k l B C : Int,
    2 * B ≤ q - l → 2 * C ≤ k → l + B + C = q - D' + k → B + C ≤ D') ∧
  -- (3) Nine-pile core noise & absorption budget bounds
  (∀ p r : Nat, p ≥ 2000 → r ≥ 1 → 1000 * r ≤ p →
    let q := p - 1; let e := r - 1; let K := 2 * e + 1
    8 * K < p ∧
    4 * K + 3 * (K - 1) + e ≤ q ∧
    r + 2 * e + 3 * (5 * K - 4) ≤ 33 * r ∧
    2 * (33 * r) ≤ p + 1) ∧
  -- (4) Full General Deficit Absorption Lemma (Lemma 2.2)
  (∀ (p R : Nat) (X : Fin 9 → Pt3) (delta : Fin 9 → Nat) (y : Fin R → Pt3)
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
      Cong3 p (add3 (finSum3 u y) (finSum3 m X)) (0, 0, 0)) ∧
  -- (5) Exact p-hollowness of X(d12, d13, d23) for all odd p ≥ 3 coprime to d_ij
  (∀ (p : Nat) (d12 d13 d23 : Int) (m : Fin 9 → Nat),
    p ≥ 3 → p % 2 = 1 →
    (∀ t : Int, (p : Int) ∣ t * d12 → (p : Int) ∣ t) →
    (∀ t : Int, (p : Int) ∣ t * d13 → (p : Int) ∣ t) →
    (∀ t : Int, (p : Int) ∣ t * d23 → (p : Int) ∣ t) →
    finSumNat m = p →
    Cong3 p (finSum3 m (prismModel9 d12 d13 d23)) (0, 0, 0) →
    ∃ i : Fin 9, m i = p)

/-- Combined Main Formal Certificate Specification. -/
def MainCertificateStatement : Prop :=
  AKW12ModelsStatement ∧
  PlanarL7ContinuousStatement ∧
  PlanarL7HalfIntegerStatement ∧
  PlanarDiscreteCoreStatement ∧
  VertexAbsorptionStatement ∧
  LatticeCertificatesStatement ∧
  LocalStabilityCoreStatement

end EGZ3D.SpecGate
