# Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of $\mathbb Z_p^3$ for Large Primes

Qian Peng (corresponding author, qianpeng@student.unimelb.edu.au) and Peiwei Wu. [Qian Peng’s ORCID](https://orcid.org/0009-0009-2486-2485) · [Peiwei Wu’s ORCID](https://orcid.org/0009-0008-3096-1669)

[Manuscript PDF](egz_zp3_exact.pdf) · [LaTeX source](egz_zp3_exact.tex) · [Zenodo DOI (v3.0.0)](https://doi.org/10.5281/zenodo.25074358) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25055993)

## Results

Write $C_n=\mathbb Z/n\mathbb Z$. The constants $s(G)$ and $\eta(G)$ force a zero-sum subsequence of length equal to the exponent of $G$, or of positive length at most that exponent, respectively. Repetitions are allowed and subsequences are indexed.

- **Exact constants.** For every prime $p\ge p_0=2^{962}$, the paper proves $s(C_p^3)=9p-8$ and $\eta(C_p^3)=8p-7$. Subgroup induction gives $s(C_n^3)=9n-8$ whenever every prime divisor of $n$ lies in $\{3,5\}\cup\{p:p\ge 2^{962}\}$. The input $s(C_5^3)=37$ is Proposition 5.6 of [Gao, Hou, Schmid, and Thangadurai](https://math.colgate.edu/~integers/h21/h21.pdf#page=16).
- **Local stability.** Let $p\ge11$ be prime and $S$ have $9p-8$ terms. If $r$ terms lie outside the inverse image of the triangular base $D=2\Delta_2\cap\mathbb Z^2$ under an affine surjection, then $66r\le p+59$ forces a $p$-term zero-sum. The proof combines an inverse cyclic estimate, the covering identity $(p-1)X(\mathbf d)=\mathbb F_p^3$, and simultaneous absorption of several exceptional terms.
- **Sharp uniform lattice stability and simultaneous finite-group lift.** A rank-three weighted table with atom cap one, no strict witness, and ambient hollow capped interior has mass at most nine. Via a packet-transfer deformation, barycentric dilation, and an upgraded gain-two absorption estimate, every deficit $0\le\delta<1/8$ forces a prismatic nine with outside mass at most $\delta$ ($C=1$) and every site weight at least $1-2\delta>3/4$ (matching the sharp common fixed-model gap $\gamma=1/8$ including $D$). In $\mathbb F_p^3$, simultaneous extraction of good characters with a correction coset, a justified rank-two width reset via Hurkens's planar flatness bound $1+2/\sqrt 3<3$, and one base-preserving kernel extension yield the explicit prime threshold $p_0=2^{962}$.
- **At seven.** Every seven-sum-free sequence in $C_7^3$ has at most $9$ large sites (multiplicity $\ge4$), and a seven-sum-free plane with at most $0,1,2,3$ large sites has length at most $19,20,22,23$, respectively (all four bounds verified from scratch). Combining this occupancy budget with a signed pencil-trace Fourier bound gives $55\le s(C_7^3)\le92$ and $49\le\eta(C_7^3)\le86$. Every **55-term** sequence having at least $48$ terms over a triangular base contains a seven-term zero-sum. At length 55 all 49 solutions of the normalized symmetric Chevalley–Warning count congruences occur. The exact values of $s(C_7^3)$ and $\eta(C_7^3)$ remain open in the manuscript.

## Python verification

Both scripts run independently from the repository root with Python 3.10 or newer and only the Python standard library. [verify_effective_and_p7.py](verify_effective_and_p7.py) uses explicit `RuntimeError` guards (zero `assert` statements) and produces byte-identical output under `python3 -I -B` and `python3 -O`.

~~~sh
python3 -I -B verify.py
python3 -I -B verify_effective_and_p7.py
python3 -O verify_effective_and_p7.py
~~~

[verify.py](verify.py) generates the 12 bounded maximal hollow integral three-polytopes, checks the lattice points (at most 23 per model), and finds a projection onto $D$ for all 42 admissible nines. Its supplementary checks cover 2,133 planar non-$D$ half-integer configurations, rational zonotope and lattice witnesses, vertex absorption, and small-prime deficit absorption.

[verify_effective_and_p7.py](verify_effective_and_p7.py) checks four components:

| Calculation | What is checked |
| --- | --- |
| Effective $2^{962}$ & sharp $1/8$ gap | Exact rational inequalities for the common gap $1/8$, open lattice window $\delta<1/8$, simultaneous box $G=2^{78}$, reset square $R=2^{15}$, rectangular final box $(2^{15},2^{15},2^{279})$, total loss $<1/198$, local absorption $132\cdot\mathrm{loss}_3<1$, and leading threshold $512\cdot2048\,N_f H_f^2\le 2^{962}$. |
| Occupancy budget & signed trace at seven | Exhaustive bitset exclusion of 10 large sites in $C_7^3$; all four planar occupancy exclusions `(20,0)`, `(21,1)`, `(23,2)`, `(24,3)` from scratch; exact signed trace $E_*(7K-B)+BD>0$ at $n=92$ proving $s(C_7^3)\le92$ and $\eta(C_7^3)\le86$; polynomial degree split $2\cdot2+5\cdot3>18$. |
| Triangular-base certificate through 48/55 | Exhaustive $r=7$ (`48` inside terms, `7` outside terms) search using side bit-masks, height-scaling symmetry, clipped-at-3 core prefilter, and exact unclipped checks, plus the full $r=1..6$ (`49..54` inside terms) table counts (1,122 profiles, 53,649 normalized tables, all 216 unrestricted sixfold sumsets). Zero complete extensions reach length 55. |
| Count residues at length 55 | Rank five for the 31 Chevalley–Warning congruence rows, explicit affine parametrization by two residues, 49 actual plane-capped examples realizing all 49 vectors, fixed $N_7=591{,}115$ witness, degree-only identities, and 49-point transvection example for short sums. |

## Lean formalization

[lean/](lean/) contains a self-contained Lean 4.35.0 development with seven Lean source files, 5,858 lines, and no Mathlib dependency. Its recorded audit covers 34 named theorems. It uses no `sorry`, `native_decide`, or custom axioms. The recorded axiom sets are contained in `{propext, Classical.choice, Quot.sound}`.

- [EGZ3D.lean](lean/EGZ3D.lean) is the package entry point. [SpecGate.lean](lean/EGZ3D/SpecGate.lean) gives the top-level specifications over exact coordinates.
- [AKW12Certs.lean](lean/EGZ3D/AKW12Certs.lean) and [AKW12Models.lean](lean/EGZ3D/AKW12Models.lean) certify all 12 models, their exact facets, completeness of their lattice-point lists over $\mathbb Z^3$, vertex minimality, facet blockers, and all 66 pairwise unimodular inequivalences. The 42 admissible nines have certified surjective projections and satisfy the three side identities. The paper invokes the published AKW classification to exhaust the bounded classes.
- [PlanarCapacitated.lean](lean/EGZ3D/PlanarCapacitated.lean) proves the arbitrary-denominator calculation on $L_7=D\cup\{(2,2)\}$, the exact count of 2,133 non-$D$ half-integer configurations, and the discrete geometric core used in Lemma 3.1 and Theorem 4.
- [AbsorptionAndLocal.lean](lean/EGZ3D/AbsorptionAndLocal.lean) contains the algebraic gain-$3/2$ estimates, the exact witness and counterexample certificates (including 27 half-weight prism instances), and the defect identities and budget inequalities. It proves the nine-site, rank-three specialization of Lemma 2.2 for $p\ge2$ and $1\le R\le(p+1)/2$, given a single-exception representation for each outlier. Its odd-modulus theorem proves that a zero-sum of length $n$ on the nine with invertible midpoint heights must use $n$ identical sites. This supplies the obstruction for the two lower bounds.
- [Audit.lean](lean/EGZ3D/Audit.lean) checks definitional agreement with the specifications and records `#print axioms`. [check_lean.py](lean/check_lean.py) and [audit_report.json](lean/audit_report.json) document the multi-kernel audit. The stored report includes `lake --wfail build`, 4,506 declarations exported by `leanexport`, the standard, paranoid, and fresh `leanchecker` checks, and 4,901 declarations accepted by the independent Rust kernel `nanoda_bin`.

The deformation and gain-two stability proof, simultaneous-chart transfer at $2^{962}$, and analytic arguments at seven are proved in the manuscript, with exact finite enumerations and rational certificates checked in `verify.py` and `verify_effective_and_p7.py`.

To reproduce the recorded Lean audit with its kernel tools installed, run

~~~sh
cd lean
python3 check_lean.py --fresh --json-out audit_report.json
~~~

[CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) contain the citation and deposit metadata. [SHA256SUMS.txt](SHA256SUMS.txt) lists the checksums of the manuscript, code, and accompanying files.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
