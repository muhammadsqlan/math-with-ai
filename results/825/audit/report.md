# Open Math Chat 825 stack sorting audit and Lean source

**The registered descent counts are strictly log-concave for every n ≥ 4.** The counting condition is that n−3 applications of West’s map produce the identity, so permutations sorting sooner are included. Shi-Mei Ma’s Theorem 4.1, submitted November 27, 2026, gives n−1 distinct negative zeros of this same descent polynomial. [Ma, Theorem 4.1](https://arxiv.org/html/2611.37621v1#S4) · [Submission record](https://arxiv.org/abs/2611.37621v1)

Newton’s inequalities give the following stronger bound for 1 ≤ k ≤ n−2. All coefficients are positive, and the two integer factors differ by n.

```math
(k+1)(n-k)w_{k-1}w_{k+1}\leq k(n-1-k)w_k^2.
```

# Earlier results

Zhang and Kitaev’s Theorem 1, equation (5), agrees in the accepted journal manuscript and arXiv v3. Section 6 left the log-concavity and real-rootedness questions open when it was written. The September 2026 correction affects Theorem 2 at threshold n−4. Gu and Wang’s Theorems 2.1 and 2.2 concern log-concavity and interlacing log-concavity at n−2. Defant’s November 2026 Theorem 1.1 concerns the descent polynomial of a single one-pass fiber. Ma proves the stronger property for precisely the n−3 iterate in #825. [Accepted manuscript](https://strathprints.strath.ac.uk/92519/1/Zhang-Kitaev-DAM-2025-Descent-generating-polynomials-for-n-3-and-n-4-stack-sortable.pdf) · [Equation (5)](https://arxiv.org/html/2503.22067v3#S2) · [Section 6](https://arxiv.org/html/2503.22067v3#S6) · [Gu and Wang](https://doi.org/10.1016/j.jcta.2022.105622) · [Defant](https://arxiv.org/html/2611.13479v1#S1.SS1)

# Independent checks

The coefficient proof in the supplied result also works. In the middle range the Eulerian recurrence gives 4D ≤ 3nB and 2A ≥ 3pB, with A the Eulerian count, D its deficit from the West count, B the Eulerian count at (n−2,k−1), and p=(k+1)(n−k). At k=1 the deficit is n+1 and A=2ⁿ−n−1. Symmetry gives the other edge. At lengths 4, 5, 6 and 7 the smallest strict gaps are 30, 351, 2,248 and 11,484. Exhaustive West-map enumeration through n=9 and coefficient checks through n=100 both agree.

`formula_strict` proves the all-length coefficient inequality from the Eulerian recurrence. `west_strict_of_KZ` proves the result for the actual filtered counts using equation (5) as its sole literature hypothesis. `west_strict_of_Ma` proves it using Ma’s root statement as its sole literature hypothesis. The corresponding all-length literature theorems remain written inputs on their respective routes. The permutations, Eulerian insertion recurrence, coefficient identifications, normalized Newton inequality, and strict comparisons are formalized. All three main theorems print exactly `propext`, `Classical.choice`, and `Quot.sound`.

# Portable replay bundle

Copy the following command to save the verified archive in the current directory. It contains `Verify825.lean`, the full audit, a read-only Lean replay script and the independent enumeration. The Lean source uses Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its SHA-256 is `6eb7ccaf57186f4b0c9c626294094f03acb4ad52decfc06be194287d8fe84951`.

[Downloadable proof sources, unpacked](bundle/)  
Original archive SHA-256: `9363cac483b82e0b38dd419e5789707b7c88810ff79bad2cedd69fb3dbd9e338`.

# Lean source

[Verify825.lean](Verify825.lean)
