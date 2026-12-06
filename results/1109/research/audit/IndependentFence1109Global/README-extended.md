# #1109 additional checked permutation and Bernstein bridges

Run `replay-extended.sh` under Lean 4.19.0 and built Mathlib 4.19.0.
If the supplied build is sparse, the script compiles missing Bernstein
dependencies in a local overlay. The prior audit and finite checker retain
the scope in README.md.

- `permInsertEquiv` is an actual inverse equivalence between all permutations
  of size n+1 and their new rank paired with their standardized n-permutation.
  It inserts by the order-preserving map that skips the new rank, not by
  an arbitrary reordering. Both inverse laws are checked.
- `greedyScan_map` and `greedy_insert_exact` verify the actual greedy statistic
  under order-preserving relabeling and under each strict signed insertion.
- `exact_permutation_polynomial` proves the weight enumerator of literal
  permutations equals the prior explicit recurrence, with the full
  finite sum reindexed by the inverse bijection. `exact_permutation_ratio`
  checks the all-order Stirling comparison of this actual enumerator.
- `bernstein_positive_transfer`, `bernstein_negative_transfer` and
  `beta_polynomial_primitive` verify the signed algebraic transfer
  identities and endpoint primitive calculations used in Huang's proof.
  Negative-direction sums are expressed by polynomial reflection.

The all-size identity between the actual permutation enumerator and the
factorial-scaled weak-map values is not checked end to end in Lean: applying
the local Bernstein identities to the global probabilistic/iterated-integral
proof is still outside Lean. The exact inequality on the actual order
polynomial is checked in `actual_order_ratio_of_published_transfer`, with
precisely that published evaluation identity as an explicit hypothesis.
Chain equality for actual weak maps remains unconditional. General
unimodality remains unresolved. No use of placeholders or native
computation in the new theorem proofs.
