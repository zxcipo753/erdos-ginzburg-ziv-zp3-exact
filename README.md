# Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of $\mathbb Z_p^3$ for $p=7$, $p=11$, and Primes $p\ge 2^{131}$

[Qian Peng](https://orcid.org/0009-0009-2486-2485) (corresponding author, qianpeng@student.unimelb.edu.au) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)

**v5.0.0 · December 12, 2026** · [Manuscript PDF](egz_zp3_exact.pdf) · [LaTeX source](egz_zp3_exact.tex) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25055993) · [Citation](CITATION.cff)

## Results

For a finite abelian group $G$ of exponent $n$, the constants $s(G)$ and $\eta(G)$ are the least lengths forcing a zero-sum subsequence of exactly $n$ terms and of between one and $n$ terms, respectively. We write $C_n=\mathbb Z/n\mathbb Z$. Selections use distinct indices and can repeat a value.

| Prime $p$ | $s(C_p^3)$ | $\eta(C_p^3)$ | Proof |
| --- | ---: | ---: | --- |
| $7$ | $55$ | $49$ | Section 8 |
| $11$ | $91$ | $81$ | Section 9 |
| $p\ge 2^{131}$ | $9p-8$ | $8p-7$ | Sections 2–7 |

Subgroup induction gives **$s(C_n^3)=9n-8$** whenever every prime divisor of $n$ belongs to $\{3,5,7,11\}\cup\{p\text{ prime}:p\ge 2^{131}\}$. This uses Harborth’s value $s(C_3^3)=19$ and [Gao, Hou, Schmid and Thangadurai, Proposition 5.6](https://math.colgate.edu/~integers/h21/h21.pdf#page=16), which gives $s(C_5^3)=37$.

### The exact values at eleven

Ten copies of each of nine sites give an avoiding sequence of length 90. Removing the ten origins gives 80 terms with no nonempty zero sum of length at most eleven. For the upper bound, an extremal exchange leaves weights $1,2,3,4,10$. Call a tenfold site an anchor and let $L$ count the anchors. The proof reduces each anchor to four copies to find a biased projection, then uses the full multiplicities within its parallel planes to force the horizontal sum.

| Anchors | Finite reduction at length 91 |
| --- | --- |
| $L=0$ | The 52 maximal light-plane histograms and the geometry of parallel slices exclude all 257 exceptional projection words up to affine reindexing. |
| $L=1$ | Of 1,353 histograms, a preliminary projection test excludes 354. The rank test covers all 1,353, including the remaining 999. |
| $L=2$ | The spatial and rank tests exclude all 840 histograms. |
| $L=3$ | The first tests exclude 410 of 469 histograms. Horizontal sizes and polynomial ranks exclude all 59 remaining cases. |
| $L=4$ | Each of three coplanar configurations and the tetrahedron starts with 63 histograms. At most three additional triples leave 42. The support bound reduces these to 30 per configuration, and the final projection test excludes every remaining case. |
| $L\ge5$ | The searches on 15 five-anchor, 360 six-anchor and 2,608 seven-anchor affine classes admit no extension. Seven designated anchors suffice for all larger cases. |

The list of 2,308 histograms consists of $999+840+469$ cases with one to three anchors. Of these, $999+840+410=2{,}249$ are excluded before the final tests. The $4\cdot42=168$ four-anchor cases are counted separately. A light sequence with a plane of mass at least 19 has length at most 66, so all clipped projections in the proof have entries at most 18.

### Seven and the large-prime range

At seven the light weights are one and two. The planar capacities are $10,14,18,21,24$ for zero through four sixfold sites. Progression counts and projected subset sums exclude the cases with few sixfold sites. The other cases use all 790 affine classes with five through nine sixfold sites.

In the large-prime argument, a rank-three lattice table with atom bound one, no strict witness and hollow capped interior has mass at most nine. At mass $9-\delta$ with $0\le\delta<1/8$, a prismatic nine has outside mass at most $\delta$ and every site has weight at least $1-2\delta$. The transfer uses affine projections and a four-dimensional Steinitz rearrangement. The local theorem applies for primes $p\ge11$ when at most $r$ of the $9p-8$ occurrences lie outside the projected triangular base and $66r\le p+59$.

## Reproducing the finite calculations

Use Python 3.12 on macOS or Linux. The Python code uses only the standard library. The reductions program uses multiprocessing with the POSIX fork method. The anchor and closure programs each compile an embedded C++17 helper in a temporary directory and require a compiler with signed and unsigned 128-bit integer support. Each program runs from the repository root without reading the outputs of another program.

~~~sh
python3 -I -B verify.py
python3 -W error -I -B verify_threshold_2_131.py
python3 -W error -I -B verify_exact_p7.py
python3 -W error -I -B verify_exact_p11_reductions.py
python3 -W error -I -B verify_exact_p11_anchors.py
python3 -W error -I -B verify_exact_p11_closure.py
~~~

To compare isolated and optimized runs of the three programs at eleven, use a temporary directory for their output.

~~~sh
set -e
out=$(mktemp -d)
for script in verify_exact_p11_reductions.py verify_exact_p11_anchors.py verify_exact_p11_closure.py
do
    python3 -W error -I -B "$script" > "$out/$script.isolated"
    python3 -W error -O "$script" > "$out/$script.optimized"
    cmp "$out/$script.isolated" "$out/$script.optimized"
done
~~~

Each program at eleven checks for zero Python assertions, floating-point literals, complex literals and nonstandard imports, in that order. It also rejects Python true division. The finite checks use explicit failures that remain active with optimization.

| Program | Scope |
| --- | --- |
| [verify.py](verify.py) | Checks the twelve bounded lattice models, the 42 admissible nines, 2,133 planar half-integer configurations, and finite absorption calculations. |
| [verify_threshold_2_131.py](verify_threshold_2_131.py) | Checks the exact rational inequalities for the Fourier estimates, planar rectangles, Steinitz lift and both full-rank deficit bounds at the prime threshold. |
| [verify_exact_p7.py](verify_exact_p7.py) | Checks lower witnesses, planar capacities, opposite slices, rational and integer projection inequalities, and the affine class searches at seven. |
| [verify_exact_p11_reductions.py](verify_exact_p11_reductions.py) | Establishes the planar list and spatial layer bounds, excludes zero and at least five anchors, and counts the initial histograms. Its intermediate bounds refer to these reductions alone. |
| [verify_exact_p11_anchors.py](verify_exact_p11_anchors.py) | Uses the planar list. Checks the plane bound, spatial incompatibilities, rank estimates, and projection counts at clipped lengths 85, 79 and 73. Checks the residual three-anchor list by set equality. |
| [verify_exact_p11_closure.py](verify_exact_p11_closure.py) | Uses the planar list and residual histograms. Checks four-anchor support, horizontal sizes and ranks at full weights, and the final 767,073 and 1,259,441 negative visits at lengths 73 and 67, respectively. |

## Lean formalization

The [companion Lean development](https://github.com/zxcipo753/erdos-ginzburg-ziv-zp3-exact/tree/main/lean) contains seven Lean files and uses Lean 4.35.0 without Mathlib. The [specifications](https://github.com/zxcipo753/erdos-ginzburg-ziv-zp3-exact/blob/main/lean/EGZ3D/SpecGate.lean) state the formal conclusions and their hypotheses.

- The lattice certificates check the twelve bounded models, their lattice points and facets, pairwise inequivalence, and the projections and side identities for the 42 admissible nines. Exhaustiveness uses the published classification of Averkov, Krümpelmann and Weltge.
- The planar certificates cover the rational calculation on $D\cup\{(2,2)\}$ and the discrete half-integer configurations. The absorption results include the gain-$3/2$ estimates, local defect identities and the nine-site specialization of Lemma 2.2 given single-exception representations.
- The odd-modulus obstruction proves that an $n$-term zero sum on the nine sites must be constant when the midpoint heights are units. The manuscript deduces the lower bounds by multiplicity and padding.

The [recorded kernel audit](https://github.com/zxcipo753/erdos-ginzburg-ziv-zp3-exact/blob/main/lean/audit_report.json) reports 34 named statements with axiom sets contained in {propext, Classical.choice, Quot.sound}. The analytic transfer, the extremal exchanges, the projection identities and the horizontal addition and rank lemmas are proved in the manuscript. The finite searches at seven and eleven are separate from the Lean development.

To reproduce the Lean audit from a complete checkout with the kernel tools installed, run

~~~sh
cd lean
python3 check_lean.py --fresh --json-out audit_report.json
~~~

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.
