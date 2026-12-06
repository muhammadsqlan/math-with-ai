# Independent audit of Open Math Chat 825

**Verified. Shi-Mei Ma had already proved a stronger theorem.** The predicate is $s^{n-3}(\pi)=12\cdots n$ for West's map, including permutations that reach the identity sooner. For all $n\ge4$ and $1\le k\le n-2$, the coefficients $w_k=w(n,k)$ satisfy $w_k^2>w_{k-1}w_{k+1}$.

## Earlier result and source scope

Shi-Mei Ma's preprint was submitted on November 27, 2026. Section 4 defines the same West iterate and descent statistic. Theorem 4.1 repeats the exact three-term polynomial and proves it has $d=n-1$ distinct negative zeros. Its proof checks $n=4$ separately and uses Lemma 4.2 and Theorem A for $n\ge5$. The polynomial is monic, so its factorization gives positive coefficients at every degree from 0 to $d$. Newton's inequalities give
`(k+1)(n-k) w[k-1] w[k+1] ≤ k(n-1-k) w[k]^2`.
The two scalar factors differ by $n>0$, yielding strict ordinary log-concavity. This earlier preprint supersedes the search conclusion in the supplied 825.md. The chronology establishes a prior implication of #825. [Ma, Theorem 4.1](https://arxiv.org/html/2611.37621v1#S4) · [Submission record](https://arxiv.org/abs/2611.37621v1)

Theorem 1, equation (5), in both the accepted journal manuscript and the September 2026 arXiv revision gives
`W = A[n] - (5/2)x A[n-2] - (n-3/2)x(1+x)A[n-3]` for $n\ge4$. Section 6 identifies log-concavity and real-rootedness as remaining questions when the authors wrote the paper. The revision corrects Theorem 2 for $n-4$. In Section 3, subtracting the exact-complexity polynomial $E_{n,n-2}$ of Theorem 11, equation (20), from $W_{n,n-2}=A_n-xA_{n-2}$ gives (5). [Zhang and Kitaev, Theorem 1](https://arxiv.org/html/2503.22067v3#S2) · [Section 3](https://arxiv.org/html/2503.22067v3#S3) · [Section 6](https://arxiv.org/html/2503.22067v3#S6) · [Accepted manuscript, pp. 4 and 23](https://strathprints.strath.ac.uk/92519/1/Zhang-Kitaev-DAM-2025-Descent-generating-polynomials-for-n-3-and-n-4-stack-sortable.pdf) · [Journal record](https://doi.org/10.1016/j.dam.2025.03.032)

Gu and Wang's Theorem 2.1 gives ordinary log-concavity in $k$ at $t=n-2$, and Theorem 2.2 gives the inequalities for interlacing log-concavity between neighboring rows at that threshold. Zhang's Theorem 1.2 recalls Brändén's real-rootedness of $A_n+c xA_{n-2}$ for $n\ge3$, $c\ge-2$. Taking $c=-1$ gives the $n-2$ threshold. Defant's November 2026 Theorem 1.1 gives ultra-log-concavity for each single-pass fiber $s^{-1}(\pi)$. The $n-3$ iterate generally involves a union of these fibers. Ma's Section 4 supplies the exact later result. [Gu and Wang, Section 2](https://doi.org/10.1016/j.jcta.2022.105622) · [Zhang, Theorems 1.2–1.3](https://arxiv.org/pdf/1408.4235#page=2) · [Defant, Theorem 1.1](https://arxiv.org/html/2611.13479v1#S1.SS1)

## Audit of the independent coefficient proof

Write $A_{n,k}=[x^k]A_n$ with coefficients extended by zero and $D=A_{n,k}-w_k$. Equation (5) gives $2D=5B+(2n-3)C$, where $B=A_{n-2,k-1}$ and $C=A_{n-3,k-1}+A_{n-3,k-2}$. Thus $D>0$ for every interior index. For $p=(k+1)(n-k)$ the normalized Eulerian inequality reads $p A_{n,k-1}A_{n,k+1}\le(p-n)A_{n,k}^2$. Writing $A=A_{n,k}$ and using $0\le w_j\le A_{n,j}$ shows that $2pD\le nA$ suffices, since the strict log-concavity gap is then at least $D^2$.

For $n\ge8$ and $2\le k\le n-3$, the Eulerian recurrence gives $B=kA_{n-3,k-1}+(n-1-k)A_{n-3,k-2}\ge2C$. Hence $4D\le (2n+7)B\le3nB$. Expanding $A$ twice gives
$A=(k+1)^2 A_{n-2,k}+(2p-n-1)B+(n-k)^2 A_{n-2,k-2}$.
The identity $p-3(n-2)=(k-2)(n-3-k)$ implies $p\ge2(n+1)$. Consequently $A\ge3pB/2$, yielding $2pD\le nA$.

At $k=1$, $D=n+1$ and $A=2^n-n-1$ by the Eulerian recurrence. For $n\ge5$, induction from $n=5$ gives $2^n\ge5(n+1)$, hence $A\ge4D$. Here $p=2(n-1)$. Reflection about $(n-1)/2$ gives $k=n-2$. At the extreme coefficients $k=0,n-1$, (5) gives $w_0=w_{n-1}=1$.

| n | Direct West row | Smallest strict gap |
|---:|---|---:|
| 4 | 1, 6, 6, 1 | 30 |
| 5 | 1, 20, 49, 20, 1 | 351 |
| 6 | 1, 50, 252, 252, 50, 1 | 2,248 |
| 7 | 1, 112, 1,060, 2,130, 1,060, 112, 1 | 11,484 |

The independent program in `check_rows.py` uses the greedy stack implementation and checks every permutation for $4\le n\le9$. It checks all coefficient inequalities and the stated deficit estimate (in its applicable range) from the recurrence through $n=100$. The respective row totals at lengths 8 and 9 are 36,960 and 339,480.

## Lean scope and replay

The source defines West's map by splitting at the largest letter, forms the actual permutation enumerator over $[n]$, and proves that its coefficients are the filtered counts. For the ordinary Eulerian polynomial, the insertion proof counts the slots preserving a word's number of descents, including the final slot, and the slots increasing that statistic. Thus the recursively defined integers are formally identified with the coefficients of the permutation sum.

* `formula_strict` proves strict log-concavity at every eligible index for the doubled coefficient expression in (5), unconditionally. `eulerianNewton` is proved directly from the Eulerian recurrence by normalizing a row with $k!(n-1-k)!$. If $f$ is this normalized row, its successor is $g_k+g_{k-1}$ for $g_k=(k+1)(n-k)f_k$ on the support. Multiplication by these weights and addition of a shifted copy preserve the required inequalities.
* `west_strict_of_KZ` proves the strict inequality for the actual counts from exactly the polynomial identity (5) at that $n$. Coefficient extraction, all index shifts including negative indices, all endpoint estimates, and Newton's bound for the Eulerian coefficients are proved in Lean. The all-length enumeration in Zhang and Kitaev's Theorem 1 remains a written input.
* `west_strict_of_Ma` proves the same strict inequality from Ma's assertion of $n-1$ distinct negative zeros of the actual enumerator. `newton` proves the full normalized real-rooted polynomial inequality. The endpoint inequality follows by induction on linear factors. Repeated differentiation and the real-root count from Rolle's theorem give the remaining inequalities. Ma's all-length real-root theorem remains a written input on this separate route.

The actual filtered West rows for lengths 4 and 5 also have direct kernel proofs using a structurally recursive evaluator proved equal to West's map. Their axiom list is `propext`, `Quot.sound`. For lengths 6 and 7 the direct filtered enumeration is checked in Python, and the coefficient comparisons from (5) are checked in Lean. The source also proves membership and absence of duplicates in its list of sortable permutations, the formula for one ordinary Eulerian descent, and both outside coefficients of (5).

The two literature statements appear as explicit theorem parameters. The checker reports exactly `propext`, `Classical.choice`, and `Quot.sound` for both implications and for the unconditional all-length coefficient theorem. The original supplied `interiorBound` and `newtonTransfer` have those three axioms. Its `smallRows` has only `propext`.

Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` were used. A fully built checkout can run `lake env lean -j 1 /absolute/path/Verify825.lean`. For the supplied machine's partial mathlib cache, `replay.py` loads the six missing standard Rolle-related modules directly from their installed source in memory. Use `python3 replay.py /path/to/mathlib4 /path/to/lean --cpu 8`. All heavy work in this audit used CPU 8 at niceness 15 with one Lean worker.
