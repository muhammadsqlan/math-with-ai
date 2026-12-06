# #1109 — sharp adjacent-coefficient comparison for fence posets

The registered all-orientation unimodality problem is still open. This audit
covers the reported weaker but sharp adjacent-coefficient result.

Given a normalized fence coefficient sequence a and the unsigned Stirling
numbers s(n,k) of the first kind, the comparison is
`a_k s(n,k+1) ≤ a_(k+1) s(n,k)`. The chains give equality.

## What Lean checked

- `FenceRatio1109.lean`: complete weighted-product comparison, all lengths,
  including zero factor constants. Proves strong log concavity inductively,
  proves the exact effect of lowering one linear factor, and handles
  transitivity without dividing by a zero coefficient. Sums of bounded
  products satisfy the same comparison.
- `FenceRecurrence1109.lean`: defines and checks the exact two-direction
  endpoint rank recurrence, constructs each nonnegative bounded-factor
  summand, and proves its all-size sharp ratio inequality. The consistently
  ascending direction gives precisely the rising factorial, whose coefficients
  satisfy the standard unsigned first-kind Stirling recurrence.
- `Insertion1109.lean`: verifies that the endpoint recurrence has the exact
  multiplicities from all possible standardized prefix rank insertions.
  The initial item counts as one record, and strict records update the
  threshold according to the edge sign. Its weighted rank insertion
  histories give exactly the recurrence polynomial.
- `WeakMaps1109.lean`: separately enumerates the literal bounded weakly
  order-preserving assignments to the signed path (reverse scan convention)
  with no duplicates. Counts the actual ascending chain and identifies its
  factorial-scaled polynomial by evaluation at every positive integer.
  The unconditional equality witness is therefore for the actual chain.
  For other orientations the comparison is formalized relative to the
  explicit hypothesis that the recurrence polynomial has the same values as
  the normalized weak-map count.

The remaining independent Lean link is the all-orientation identification
of the rank-record polynomial with the normalized literal weak-map count.
The paper proves that identification for permutation record weightings;
this audit verifies exact standardized rank insertion transitions but does
not independently formalize the global permutation bijection or the paper's
Bernstein/probabilistic transfer argument. No unproved proposition is declared
as an axiom. The fresh audit lists only standard Lean axioms. Do not interpret
the result as machine-proven all-orientation fence unimodality or new priority.

## Independent computation

`verify_independent.py` compares the rank polynomial with exact weak-map
counts at every integer from 0 through n, for all 2,047 orientations through
11 vertices and for 128 randomly seeded reproducible 24-vertex orientations.
It also checks the cross-multiplied coefficient comparison and unimodality
for those instances. This does not independently rerun the original
8,388,608-representative sweep through 24.

## References and replay

- [Kahane, §3 and §7.1](https://arxiv.org/html/2607.11225v2)
- [Huang, Theorem 1.1 and Proposition 5.3](https://arxiv.org/html/2607.22767v2)

Run `bash replay.sh` with Lean 4.19.0 and built Mathlib v4.19.0
(commit c44e0c8ee63ca166450922a373c7409c5d26b00b); set
`LEAN_BIN_DIR` and `MATHLIB_ROOT` to absolute paths if needed.
Run the separate check using `python -B verify_independent.py`.
