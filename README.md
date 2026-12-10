# Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of $\mathbb{Z}_p^3$ for Large Primes

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`) and Peiwei Wu  
**Zenodo Preprint:** [10.5281/zenodo.25058532](https://doi.org/10.5281/zenodo.25058532) (Concept DOI: [10.5281/zenodo.25055993](https://doi.org/10.5281/zenodo.25055993))

## Main Results

- **Exact Rank-Three Constants for Large Primes:** There exists an ineffective threshold $p_0$ such that for every prime $p \ge p_0$,
  $$s(\mathbb{Z}_p^3) = 9p - 8 \qquad \text{and} \qquad \eta(\mathbb{Z}_p^3) = 8p - 7.$$
- **Odd Composite Exponents:** Combining this with the known small-prime evaluations $s(\mathbb{Z}_3^3) = 19$ and $s(\mathbb{Z}_5^3) = 37$ and multiplicative subgroup induction yields $s(\mathbb{Z}_n^3) = 9n - 8$ for every positive integer $n$ whose prime divisors all lie in $\{3, 5\} \cup \{p \ge p_0\}$.
- **Effective Local Stability ($p \ge 2000$):** No $p$-zero-sum-free sequence of length $9p - 8$ in $\mathbb{F}_p^3$ places at least $(9 - 1/1000)p$ terms inside any affine triangular prism $\pi^{-1}(D)$ ($D = 2\Delta_2 \cap \mathbb{Z}^2$), established via a general multi-outlier deficit absorption lemma valid in arbitrary dimension $d$ and the unrestricted sumset identity $(p-1)X(\mathbf{d}) = \mathbb{F}_p^3$.
- **Window-Independent Weighted Stability & Direct Finite-Group Lift:** Proved via slice-flatness compactness over $\mathbb{Z}^3$, a planar capacitated theorem, exact-mass weight rounding, ambient-lattice descent, quantitative vertex absorption with gain $\ge 3/2$, an exact-integer certificate over the twelve bounded maximal hollow integral 3-polytopes of Averkov–Krümpelmann–Weltge, and a direct finite-group interior-chart compactness lift stepping through chart ranks $r = 0, 1, 2, 3$.

## Repository Contents

- `egz_zp3_exact.tex` / `egz_zp3_exact.pdf` — Complete manuscript.
- `verify.py` — Standalone pure-Python verification script (standard library only, exact integer and rational arithmetic) certifying all twelve bounded maximal hollow 3-polytopes (42/42 admissible 9-sets project onto $D$, $\max_K |K \cap \mathbb{Z}^3| = 23$), planar capacitated checks (2,133 non-$D$ half-integer configurations), exact zonotope/lattice witness tests, and exhaustive finite-field deficit-absorption checks for $p = 5, 7$.
- `lean/` — Self-contained pure-kernel **Lean 4.35.0** formalization (`EGZ3D`, 7 Lean files, 5,858 lines, **zero Mathlib dependency**, zero `sorry`, zero custom axioms, zero `native_decide`, axiom footprints strictly within `{propext, Classical.choice, Quot.sound}`):
  - `lean/EGZ3D/SpecGate.lean` — Transparent, human-auditable top-level specifications over exact integer arithmetic.
  - `lean/EGZ3D/AKW12Certs.lean` & `lean/EGZ3D/AKW12Models.lean` — Complete pure-kernel certification of all 12 AKW maximal integral lattice-free 3-polytopes (exact facets, unbounded $\mathbb{Z}^3$ lattice-point completeness, vertex minimality with no redundant vertices, maximal hollowness, all 66 pairwise unimodular inequivalences, and exhaustion showing all 42 admissible 9-sets are affine prism copies satisfying the side identity $B_{ij}^+ + B_{ij}^- = A_i + A_j$, with 0 non-prism witnesses).
  - `lean/EGZ3D/PlanarCapacitated.lean` — Arbitrary-denominator planar capacitated theorem on $L_7 = D \cup \{(2,2)\}$, exact count of 2,133 non-$D$ half-integer configurations, and discrete geometric core of Lemma 3.1 and Theorem 4.
  - `lean/EGZ3D/AbsorptionAndLocal.lean` — Algebraic gain-$\ge 3/2$ vertex absorption estimates (Lemma 5.1 & Theorem 5), exact strict-witness and counterexample certificates (including all 27 half-weight prism absorption instances), Section 2 defect/budget bounds, the full General Deficit Absorption Lemma (Lemma 2.2) for all $p \ge 2$ and $1 \le R \le (p+1)/2$, and the odd-modulus lower bound certifying $s(C_n^3) \ge 9n - 8$ and $\eta(C_n^3) \ge 8n - 7$.
  - `lean/EGZ3D/Audit.lean` — Definitional (`rfl`) spec-gate locks and `#print axioms` audit for all 34 target theorems.
  - `lean/check_lean.py` & `lean/audit_report.json` — Standalone multi-kernel verifier reproducing `lake --wfail build`, `#print axioms`, `leanexport` (4,506 exported declarations), `leanchecker`, `leanchecker-paranoid`, `leanchecker --fresh`, and the independent Rust kernel `nanoda_bin` (4,901 checked declarations, 0 errors).
  - *Scope boundary:* The topological compactness, real-limit extraction, and finite-group Fourier-analytic steps (Sections 3, 5, and 6) remain in the prose manuscript.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` — Release metadata and checksums.

## Running Verification

### Python exact-integer verifier
```bash
python3 verify.py
```

### Lean 4.35.0 & multi-kernel (`nanoda_bin`) audit
```bash
cd lean
python3 check_lean.py --fresh --json-out audit_report.json
```

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
