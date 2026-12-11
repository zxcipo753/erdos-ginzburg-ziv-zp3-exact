# Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of $\mathbb Z_p^3$ at Seven and for Large Primes

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

[Manuscript PDF](egz_zp3_exact.pdf) · [LaTeX source](egz_zp3_exact.tex) · [Zenodo DOI (v4.0.0)](https://doi.org/10.5281/zenodo.25076549) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25055993)

## Results

Write $C_n=\mathbb Z/n\mathbb Z$. The constants $s(G)$ and $\eta(G)$ force a zero-sum subsequence of length equal to the exponent of $G$, or of positive length at most that exponent, respectively. Repetitions are allowed and subsequences are indexed.

- **Exact constants at seven and for large primes.** For $p = 7$ and for every prime $p\ge p_0=2^{131}$, the paper proves $s(C_p^3)=9p-8$ and $\eta(C_p^3)=8p-7$. In particular, at the smallest previously open prime $p = 7$,
  $$s(C_7^3) = 55, \qquad \eta(C_7^3) = 49.$$
  Subgroup induction gives $s(C_n^3)=9n-8$ whenever every prime divisor of $n$ lies in $\{3,5,7\}\cup\{p:p\ge 2^{131}\}$ (combining Harborth's $s(C_3^3)=19$, Proposition 5.6 of [Gao, Hou, Schmid, and Thangadurai](https://math.colgate.edu/~integers/h21/h21.pdf#page=16) for $s(C_5^3)=37$, and our exact theorem at $p=7$ and $p\ge 2^{131}$).
- **Local stability and deficit absorption.** Let $p\ge11$ be prime and $S$ have $9p-8$ terms. If $r$ terms lie outside the inverse image of the triangular base $D=2\Delta_2\cap\mathbb Z^2$ under an affine surjection, then $66r\le p+59$ forces a $p$-term zero-sum. More generally, the deficit absorption lemma (Lemma 2.2) absorbs up to $(p+1)/2$ outside terms over any modular prismatic nine $X(\mathbf d)$ satisfying $(p-1)X(\mathbf d)=\mathbb F_p^3$.
- **Sharp uniform lattice stability and effective threshold $2^{131}$.** A rank-three weighted table with atom cap one, no strict witness, and ambient hollow capped interior has mass at most nine. Via packet-transfer deformation, barycentric dilation, and an upgraded gain-two absorption estimate, every deficit $0\le\delta<1/8$ forces a prismatic nine with outside mass at most $\delta$ ($C=1$) and every site weight at least $1-2\delta>3/4$ (matching the sharp common fixed-model gap $\gamma=1/8$ including $D$). In $\mathbb F_p^3$, multiplicative-growth Fourier reservoirs ($G_0=393{,}217$, $G_1=6300\cdot2^{29}+1$) with zero exception fraction, a four-dimensional Steinitz rearrangement lift separating determinant feasibility from per-site shaving, a Hurkens planar width reset, and three concentric planar rectangles $Q_c=(16,40)\subset Q_m=(48,160)\subset Q_b=(2048,4096)$ establish the explicit prime threshold $p_0=2^{131}$.
- **Complete exact closure at seven ($s(C_7^3)=55$, $\eta(C_7^3)=49$).** An unrestricted multiplicity compression lemma reduces extremal 7-sum-free sequences in $\mathbb F_7^3$ to multiplicities in $\{1,2,6\}$ with 3-AP-free support and no centered triple outside any site of multiplicity $\ge2$. Exhaustive planar search gives exact compressed capacities $[10,14,18,21,24]$ for $0,\dots,4$ sixfold sites, proves saturation of all 15 four-sixfold planar templates, and establishes $C_5$ cross bounds $(8,12,4,8)$ forcing opposite-pair caps $10$ and $14$ (immediately excluding coplanar $L=4$ via $|S|\le 54$). At exact length $n=55$: $L\in\{0,1,2\}$ is excluded by a one-parameter exact rational Fourier certificate; $L=3$ (triangle) and noncoplanar $L=4$ (tetrahedron) are excluded by exact integer 57-pencil certificates combining seven forbidden simplex-sumset equalities, the anchor 3-AP equality, and the exact 3-AP-free cubic identity $A_3(V)-3D(V)=-686|V|-|V|^3+3|V|^2$; and all $6+63+259+458+4=790$ affine core orbits for $L\in\{5,6,7,8,9\}$ are excluded by clique/sumset search, while $L=10$ is empty.

## Python verification

All three scripts run independently from the repository root with Python 3.10 or newer and only the Python standard library. Both [verify_threshold_2_131.py](verify_threshold_2_131.py) and [verify_exact_p7.py](verify_exact_p7.py) use explicit `RuntimeError` guards (zero `assert` statements, zero floating-point constants) and produce byte-identical output under `python3 -W error -I -B` and `python3 -W error -O`.

~~~sh
python3 -I -B verify.py
python3 -W error -I -B verify_threshold_2_131.py
python3 -W error -O verify_threshold_2_131.py
python3 -W error -I -B verify_exact_p7.py
python3 -W error -O verify_exact_p7.py
~~~

| Script | What is checked |
| --- | --- |
| [verify.py](verify.py) | Generates the 12 bounded maximal hollow integral three-polytopes, checks their lattice points (at most 23 per model), verifies projections onto $D$ for all 42 admissible nines, and checks 2,133 planar non-$D$ half-integer configurations, rational zonotope/lattice witnesses, vertex absorption, and small-prime deficit absorption. |
| [verify_threshold_2_131.py](verify_threshold_2_131.py) | Exact rational (`Fraction`) verification of every parameter inequality at $p\ge2^{131}$: multiplicative-growth reservoirs ($G_0=393{,}217$, $G_1=6300\cdot2^{29}+1$), Hurkens planar width reset ($w_x=13/6$, $w_y=29/4$), concentric rectangles $Q_c\subset Q_m\subset Q_b$, superlattice medial-triangle and exterior-side charges, 4D Steinitz feasibility $4J(B)H(B)\le P$, and both full-rank deficit bounds ($<0.1105<1/8$ and $<0.1204<1/8$). |
| [verify_exact_p7.py](verify_exact_p7.py) | Complete pure-stdlib exact integer/`Fraction` certification of $s(C_7^3)=55$ and $\eta(C_7^3)=49$: explicit 48/54 lower witnesses; compressed planar caps $[10,14,18,21,24]$; saturation and $C_5$ cross bounds $(8,12,4,8)$ across all 15 four-sixfold templates (excluding coplanar $L=4$); exact $L\le2$ rational certificate; exact 9-identity integer Fourier margins for $L=3$ ($+17{,}040{,}434{,}341$ over $1{,}588{,}944$ profiles) and $L=4$ tetrahedron ($+9{,}703{,}229{,}284$ over $2{,}883{,}939$ profiles); and exhaustive core-orbit exclusions for all $790$ affine orbits at $L\in\{5..9\}$ plus emptiness at $L=10$. |

## Lean formalization

[lean/](lean/) contains a self-contained Lean 4.35.0 development with seven Lean source files, 5,858 lines, and no Mathlib dependency. Its recorded audit covers 34 named theorems. It uses no `sorry`, `native_decide`, or custom axioms. The recorded axiom sets are contained in `{propext, Classical.choice, Quot.sound}`.

- [EGZ3D.lean](lean/EGZ3D.lean) is the package entry point. [SpecGate.lean](lean/EGZ3D/SpecGate.lean) gives the top-level specifications over exact coordinates.
- [AKW12Certs.lean](lean/EGZ3D/AKW12Certs.lean) and [AKW12Models.lean](lean/EGZ3D/AKW12Models.lean) certify all 12 models, their exact facets, completeness of their lattice-point lists over $\mathbb Z^3$, vertex minimality, facet blockers, and all 66 pairwise unimodular inequivalences. The 42 admissible nines have certified surjective projections and satisfy the three side identities. The paper invokes the published AKW classification to exhaust the bounded classes.
- [PlanarCapacitated.lean](lean/EGZ3D/PlanarCapacitated.lean) proves the arbitrary-denominator calculation on $L_7=D\cup\{(2,2)\}$, the exact count of 2,133 non-$D$ half-integer configurations, and the discrete geometric core used in Lemma 3.1 and Theorem 4.
- [AbsorptionAndLocal.lean](lean/EGZ3D/AbsorptionAndLocal.lean) contains the algebraic gain-$3/2$ estimates, the exact witness and counterexample certificates (including 27 half-weight prism instances), and the defect identities and budget inequalities. It proves the nine-site, rank-three specialization of Lemma 2.2 for $p\ge2$ and $1\le R\le(p+1)/2$, given a single-exception representation for each outlier. Its odd-modulus theorem proves that a zero-sum of length $n$ on the nine with invertible midpoint heights must use $n$ identical sites. This supplies the obstruction for the two lower bounds.
- [Audit.lean](lean/EGZ3D/Audit.lean) checks definitional agreement with the specifications and records `#print axioms`. [check_lean.py](lean/check_lean.py) and [audit_report.json](lean/audit_report.json) document the multi-kernel audit. The stored report includes `lake --wfail build`, 4,506 declarations exported by `leanexport`, the standard, paranoid, and fresh `leanchecker` checks, and 4,901 declarations accepted by the independent Rust kernel `nanoda_bin`.

The deformation and gain-two stability proof, the multiplicative-growth chart and Steinitz-lifting transfer at $2^{131}$, and the compression and Fourier arguments at seven are proved in the manuscript, with all finite enumerations and exact rational/integer certificates independently verified in `verify.py`, `verify_threshold_2_131.py`, and `verify_exact_p7.py`.

To reproduce the recorded Lean audit with its kernel tools installed, run

~~~sh
cd lean
python3 check_lean.py --fresh --json-out audit_report.json
~~~

[CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) contain the citation and deposit metadata. [SHA256SUMS.txt](SHA256SUMS.txt) lists the checksums of the manuscript, code, and accompanying files.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
