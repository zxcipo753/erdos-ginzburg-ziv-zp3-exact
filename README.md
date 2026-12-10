# Exact Erdős–Ginzburg–Ziv and Short Zero-Sum Constants of $\mathbb{Z}_p^3$ for Large Primes

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`) and Peiwei Wu  
**Zenodo Preprint:** [10.5281/zenodo.25055994](https://doi.org/10.5281/zenodo.25055994) (Concept DOI: [10.5281/zenodo.25055993](https://doi.org/10.5281/zenodo.25055993))

## Main Results

- **Exact Rank-Three Constants for Large Primes:** There exists an ineffective threshold $p_0$ such that for every prime $p \ge p_0$,
  $$s(\mathbb{Z}_p^3) = 9p - 8 \qquad \text{and} \qquad \eta(\mathbb{Z}_p^3) = 8p - 7.$$
- **Odd Composite Exponents:** Combining this with the known small-prime evaluations $s(\mathbb{Z}_3^3) = 19$ and $s(\mathbb{Z}_5^3) = 37$ and multiplicative subgroup induction yields $s(\mathbb{Z}_n^3) = 9n - 8$ for every positive integer $n$ whose prime divisors all lie in $\{3, 5\} \cup \{p \ge p_0\}$.
- **Effective Local Stability ($p \ge 2000$):** No $p$-zero-sum-free sequence of length $9p - 8$ in $\mathbb{F}_p^3$ places at least $(9 - 1/1000)p$ terms inside any affine triangular prism $\pi^{-1}(D)$ ($D = 2\Delta_2 \cap \mathbb{Z}^2$), established via a general multi-outlier deficit absorption lemma valid in arbitrary dimension $d$ and the unrestricted sumset identity $(p-1)X(\mathbf{d}) = \mathbb{F}_p^3$.
- **Window-Independent Weighted Stability & Direct Finite-Group Lift:** Proved via slice-flatness compactness over $\mathbb{Z}^3$, a planar capacitated theorem, exact-mass weight rounding, ambient-lattice descent, quantitative vertex absorption with gain $\ge 3/2$, an exact-integer certificate over the twelve bounded maximal hollow integral 3-polytopes of Averkov–Krümpelmann–Weltge, and a direct finite-group interior-chart compactness lift stepping through chart ranks $r = 0, 1, 2, 3$.

## Repository Contents

- `egz_zp3_exact.tex` / `egz_zp3_exact.pdf` — Complete manuscript.
- `verify.py` — Standalone pure-Python verification script (standard library only, exact integer and rational arithmetic) certifying all twelve bounded maximal hollow 3-polytopes (42/42 admissible 9-sets project onto $D$, $\max_K |K \cap \mathbb{Z}^3| = 23$), planar capacitated checks, exact zonotope/lattice witness tests, and exhaustive finite-field deficit-absorption checks for $p = 5, 7$.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `SHA256SUMS.txt` — Release metadata and checksums.

## Running Verification

```bash
python3 verify.py
```

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the problem, directed the proof strategy, and take responsibility for the content of the paper. AI assistants (Codex and Antigravity) contributed to proof exploration, verification scripting, and manuscript drafting.
