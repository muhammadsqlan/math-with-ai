# A planar fractional path-packing optimum of 26/3

These mathematical notes accompany the original research record.

## Check the mathematics

Run `python -B mathdata.py` for an exact check using Python’s standard library. The code checks that the drawing has no edge crossings, tests the three forests for cycles, recomputes every edge weight from its three votes, checks all ten degree bounds, checks all 1,013 groups of at least two vertices and verifies all twelve coefficients of the upper-bound sum.

For any chosen group of k vertices, each forest contains at most k − 1 internal edges. Averaging the three incidence vectors therefore preserves every group bound. The degrees can be checked separately. This makes the displayed weighting feasible.

Write d(X) for the sum of arbitrary legal weights at X. Add the bounds at A, C and D once and at B, U and V twice. Add the internal-edge bound on {B, S, C, D, T} and the four individual bounds on SC, TD, UP and VQ. Each of the twelve weights occurs three times, so 3T ≤ 6 + 12 + 4 + 4 = 26. The feasible weighting totals 26/3, proving equality. Since 3 is the reduced denominator, the value disproves the dyadic assertion of Conjecture 1.3(2). The conjectured equality with the log canonical threshold in part (1) remains a separate question.
