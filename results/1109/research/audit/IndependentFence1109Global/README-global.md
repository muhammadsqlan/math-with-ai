# #1109 — the sharp adjacent comparison is now verified end to end

This audit is for the sharp adjacent-coefficient comparison, **not** the
registered problem of full unimodality for every fence. General unimodality
is not settled. Two earlier README files document the then-open bridge; this
new replay closes that bridge.

**Main theorem.** `Fence1109.literal_weak_map_ratio`: let `p` be the
factorial-normalized order polynomial for any Boolean fence orientation
word, characterized by evaluating to `n! * weakCount` at every positive
integer. Then for each index k, its coefficients a satisfy
`a_k * s(n,k+1) ≤ a_(k+1) * s(n,k)`, where `s` has the standard unsigned
first-kind Stirling recurrence. `Fence1109.exact_weak_evaluation` proves
that such a polynomial exists: it is precisely the previously checked
recurrence polynomial. The published-transfer hypothesis from the previous
audit is no longer needed. `Fence1109.literal_chain_equality` proves
sharpness on actual chain order polynomials.

The weak-map model uses finite lists of colors in 0,...,m-1 read from newest
vertex to oldest and checks the corresponding weak inequality at every
directed edge of the path. This gives exactly the weakly order-preserving
assignments: edge inequalities imply all inequalities in the generated
partial order by transitivity. `weakLists_exact` and `weakLists_nodup`
verify the endpoint lists without missing or repeated assignments.

## New global evaluation proof

- **Integration1109**: define the exact rational-polynomial primitive with
  zero constant term; check its derivative and uniqueness, endpoint integral,
  both signed forward/backward transfer operators, and an integration-by-
  parts adjoint identity. Iterate adjointness for arbitrary words and prove
  the Bernstein beta endpoint value.
- **WeakTransfer1109, WeakSymmetry1109**: realize the backward operator by
  actual Bernstein coefficients of the literal weak-map colors, prove the
  full word action and its endpoint value, and remove reversal and sign flip
  by checked finite adjointness of the weak-map step.
- **ForwardBasis1109, GlobalBridge1109**: identify the forward operator's
  basis transition with the previous rank recurrence for both signs; prove its
  factorial-scaled global Bernstein density, take the endpoint integral,
  and obtain the exact weak-map evaluation. This is a rational-polynomial
  proof with no probabilistic oracle or numerical integration.
- **GlobalBridge1109.literal_greedy_weak_evaluation** additionally attaches
  the already checked bijection/reindexing of *literal permutations* to this
  result, proving the complete published greedy-record evaluation identity.

Lean 4.19.0 replay: `./replay-global.sh`. Set `LEAN_BIN_DIR` and
`MATHLIB_ROOT` to absolute paths if necessary. The sparse-build fallback
compiles needed Mathlib Bernstein dependencies into a local overlay.
Fresh axiom audit: `propext`, `Classical.choice`, and `Quot.sound` only.
No custom assumptions, placeholders or native computation in these proofs.

The separate finite sweep logged in this bundle is unchanged from the
previous audit, not a fresh exhaustive comparison through 24 vertices.
