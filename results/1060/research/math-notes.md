# Why the fixed limit is 13

Take N suspect coins with exactly one cycling coin and no extra known genuine coins for padding. All ordinary coins have the same positive mass. For the cycling coin, light < ordinary < heavy. The starting phase is unknown. Its phase advances after a pan appearance and holds through an absence. The four left and right sets are disjoint and equal in size each time. They are chosen in advance. Only the label of the cycling coin must be returned.

For each coin, collect its possible four-symbol readings, one per possible starting phase. Write + for left heavier, − for right heavier and 0 for level. A working plan gives disjoint sets to different labels. Different phases of one label may give the same reading.

The first six routes are OLOR, LRRL, LROR, LRLR, LORO and LOLL. For routes 7 through 12, exchange L and R in routes 1 through 6. Coin 13 uses OOOO. Each mirror pair contributes one coin per pan whenever it participates. The pan sizes by round are 5, 4, 4 and 5. The accompanying replay JSON contains every pan and every phase reading. Thirty-nine label/phase cases give 37 records. Each record identifies just one label. Record 0000 belongs to label 13 in all three phases.

## The upper bound

Let n_j count labels appearing in exactly j rounds. If these reading sets are disjoint, the following counts hold.

| Pan appearances | All-level readings | One-tilt readings | Two-tilt readings | Three-tilt readings |
| --- | --- | --- | --- | --- |
| 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 2 | 0 | 0 |
| 2 | 0 | 2 | 1 | 0 |
| 3 | 0 | 0 | 3 | 0 |
| 4 | 0 | 0 | 1 | 2 |

This table counts distinct readings for one fixed route as its initial phase varies. With two appearances, the starts L, H and G produce two tilts, one early tilt and one late tilt, respectively. With three appearances, the genuine phase falls in a different used round for each start. With four, a genuine start gives genuine, light, heavy, genuine. The other two starts each give three tilts, with their genuine round in different positions.

There is a single all-level record, so n_0 + n_1 ≤ 1. There are eight one-tilt records. Thus n_1 + n_2 ≤ 4. There are 24 two-tilt records because we can choose two of four rounds six ways and each pair can tilt in four directions. Thus n_2 + 3n_3 + n_4 ≤ 24. A four-use coin starting genuine gives 0±±0, which allows just four different records. Thus n_4 ≤ 4.

Suppose N ≥ 14. At least 13 coins appear at least twice. Each uses one of the 24 two-tilt records and each three-use coin needs two additional such records. Thus 13 + 2n_3 ≤ 24, giving n_3 ≤ 5. It follows that N = (n_0+n_1) + n_2 + n_3 + n_4 ≤ 1 + 4 + 5 + 4 = 14. Reaching 14 saturates all four bounds. Since n_2 = 4, all eight one-tilt records are taken and n_1 = 0. The forced counts are (1,0,4,5,4). They use 0 + 8 + 15 + 16 = 39 appearances. If k_j coins occupy each pan in round j, the same total is 2(k_1+k_2+k_3+k_4), an even integer. This contradiction excludes 14. Together with the exhibited schedule it proves the fixed optimum of 13.

## Reproduction

Running `python -B certificate.py` simulates the two actual pan masses for every label and phase, checks unique identification, checks the local reading-count table for all 81 possible routes, and enumerates the 14-label count vectors consistent with the bounds. Choosing masses 1, 2 and 3 in that simulation is sufficient for checking signs because equal pan sizes cancel ordinary mass. Generality for arbitrary fixed plans is supplied by the counting proof above and the archived Lean result.

The project review records a complete Lean 4.36.0 replay of the lower and upper bounds in the signed-outcome model with ordinary axioms. The film-production run replayed the pan and counting certificate in Python. The adaptive result is credited to the original authors. No priority claim is made.
