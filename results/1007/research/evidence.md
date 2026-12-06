# Six marks and the missing distances

Prepared privately for Saqlain, Open Math #1007, 5 December 2026.

## Statement and numerical values

Let U be any positive integer. Each ruler has six distinct integer marks, normalized to start at zero, with largest mark at most U. Every positive difference of two marks is used at most once across all the rulers. With b rulers there are 15b used distances, so m = U − 15b distances in {1,…,U} are missing.

Let x be the unique solution of tan(x) = x in (π, 3π/2), and let c = (−10 sin(x)/x − 2)/8. Put ε = (5/4)[c − (2/x) sin(xc/2)]. Then m/U ≥ c + ε, for every U ≥ 1, including scopes admitting only the empty family. The exact value of this lower bound is the expression c + ε. Its decimal expansion begins 0.0215525466526686646985. Expressed as a percentage, it begins 2.15525466526686646985%. The earlier asymptotic lower bound c begins 2.15420352640270717603%. The gain is about 0.00105114 percentage points. The theorem gives no packing that attains the constant and no matching upper bound for the optimal missing fraction.

## Walkthrough of the diagrams

The marks 0, 1, 4, 10, 12 and 17 have all differences from 1 to 17 except 14 and 15. The two three-mark rulers show the family rule on a smaller scale. Their mark sets are {0,1,4} and {0,2,7}, with distance lists {1,3,4} and {2,5,7}. They miss 6 in the interval from 1 through 7. The six-mark theorem does not apply to these two three-mark examples.

The grid takes a step of 2y radians, where y = x/(2U+1). The integer d has angle 2dy and horizontal position cos(2dy). To see the connection with rulers, represent the mark a by the unit arrow at angle 2ay. Expand the squared length of the sum of a ruler's six arrows. The diagonal terms give 6, and each unordered pair of marks contributes twice the cosine of the angle difference. Adding these expansions over the b rulers gives 6b + 2 Σ_used cos(2dy) ≥ 0. The full grid sum is fixed. Replacing the used sum by the full sum minus the missing sum ties the missing cosines to m.

Each missing distance has its own grid position. To minimize m cosines on this arc, choose consecutive positions closest to π, the leftmost angle. The sum of a consecutive block starting at k is cos((2k + m − 1)y) sin(my)/sin(y). Since 0 ≤ my < π, the missing sum is at least −sin(my)/sin(y). Rødseth's general bound for separated unit-circle points also implies this estimate. At U = 20, the five closest grid positions are 12, 13, 14, 15 and 16. This is a comparison block. The diagram does not assert that this block is the complement of a packing.

The unrolled arc uses U = 40 and 80 and displays m = 4 and 8 for visibility. Doubling the grid also doubles the number required for a fixed fraction. The highlighted angular span stays positive as the grid grows. The percentage in these two scale illustrations was chosen for legibility. The proof uses the positive missing fraction forced by the six-mark count.

For the finite estimate put V = U + 1/2, p = m/V, and h(t) = t − (2/x) sin(xt/2). The squared-arrow identity, the block bound and the finite full-grid sum yield p ≥ c + (5/4)h(p) + 3/(4V) for a nonempty family. Since h is nonnegative and increasing for t ≥ 0, p ≥ c and h(p) ≥ h(c). As m/U ≥ p, this gives the stated constant. For an empty family m/U = 1. This last finite estimate is why the quantifier is every U, beyond the large-size picture in the animation.

## Verification and sources

The written proof explains the circle argument. The original Lean 4.36.0 certificate checked five exact arithmetic comparisons. The independent Lean 4.19.0 verification with mathlib also checked the full universally quantified packing theorem, the stronger analytic bound, and existence and uniqueness of x. Its kernel axiom report lists propext, Classical.choice and Quot.sound. The exact rational decimal checker uses integer arithmetic and Taylor bounds. Historical priority is outside the scope of the lesson.

On 5 December 2026 the independent evidence archive was recovered from the private review page and checked against SHA-256 aaa9e92533984e45f3e980a3fb51dacf782c74e41768b6b8b59c4c829c1f820f and its internal manifest. The complete Lean 4.19.0 source and the exact interval checker were rerun successfully during production. The archived Lean 4.36.0 check is identified separately in the review log.

Ma and Yi, An Almost-Covering Threshold for Golomb-Ruler Difference Packings, Theorem 3.1 and its six-mark specialization immediately after the proof.
https://arxiv.org/html/2608.13739v1#S3

Ø. J. Rødseth, Exponential Sums and Distinct Points on Arcs, equation (4), printed page 4. The separated-point estimate is earlier work.
https://arxiv.org/pdf/0812.4653#page=4

Related comparison in Ho's graceful clique formulation, Corollary 4.4 and discussion on printed page 21.
https://hexagonmath.org/pdf/2610.00316v2#page=21

Private independent review, complete proof, Lean source, exact arithmetic check and logs.
https://github.com/muhammadsqlan/math-with-ai/blob/main/results/1007/audit/report.md
