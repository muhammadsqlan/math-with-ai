### Setting and the published construction

A vertex is a port of one small square. Around each square the ports form the cycle N–E–S–W–N. Across a bridge the port E of square (x, y), for example, meets the port W of (x+1, y). The distance d is the fewest edges between two vertices. A strength-three tower supplies max(3−d, 0). Total reception must be at least two at every vertex.

Let Pₙ be the union of all vertices of the centered 2n by 2n patch of octagons, with shared vertices counted once. The density of a placement A is the limit, when it exists, of |A ∩ Pₙ| / |Pₙ|. The lower limiting density is the liminf of that same sequence.

In the published upper bound, r = (y−x) modulo 6. In order r = 0 through 5 the tower ports are W, empty, E, N, empty, S. Six consecutive squares in one column contain four towers on 24 vertices. Whole periods fill the interior of a large patch. The incomplete periods and partial squares along its sides contribute a fraction tending to zero. Every vertex receives enough, as the six rows below show.

| r | N | E | S | W |
|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | 2 | 3 |
| 1 | 3 | 2 | 3 | 2 |
| 2 | 2 | 3 | 2 | 2 |
| 3 | 3 | 2 | 2 | 2 |
| 4 | 2 | 3 | 2 | 3 |
| 5 | 2 | 2 | 3 | 2 |

For the worked example, take E(0,0). A path from W(0,0) goes through N(0,0) to the target. From S(1,0), a path goes through W(1,0) and crosses the bridge. Each takes two steps and contributes 3−2 = 1. These are the only towers within two steps, so the reception is 1+1 = 2. Two shortest paths from the same tower still give a single contribution from that tower.

Jillian Cervantes and Pamela E. Harris proved the upper bound and asked about optimality. See Definition 4.2, Theorem 4.6 and Question 6 in the journal version. The same construction is Theorem 4.5 in the preprint. [Published article](https://doi.org/10.1007/s40687-026-00623-0) · [Authors’ preprint](https://arxiv.org/abs/2408.13331)

### The matching lower bound

Count marks for an arbitrary working placement. A square containing a tower keeps two marks. Each tower sends one mark to its neighbor across its own bridge. Each opposite pair of towers sends one mark in each perpendicular direction. An E–W pair sends north and south. An N–S pair sends east and west.

An occupied square with k towers and q opposite pairs supplies 2+k+2q marks. For k = 0, 1, 2, 3, 4 the largest possible totals are 0, 3, 6, 7, 10 respectively. For k = 2 the maximum occurs with an opposite pair. For k = 3 exactly one opposite pair is present. For k = 4 there are two. Each total is at most 3k.

Consider the north port of an empty square. A facing tower across the north bridge can reach it in one step. An inward-facing tower in the east or west neighbor can reach it in two. Each of those cases supplies a tower mark. If all three towers are absent, the only possible positive contributions come from the E and W ports of the northern neighbor. Both are two steps away and each supplies one. Reception two forces both, which send a pair mark south. Rotating this argument gives an accounting mark for each of the four ports. A tower mark can account for the port at its bridge and the two adjacent ports. A pair mark can account for the port at its bridge only. Thus one mark can never account for all four ports. Every empty square receives at least two marks, and every occupied square already keeps two.

For a w by h rectangle of small squares, 2wh marks are required. These come from towers in the rectangle or its one-square border. If these towers number T, then 2wh ≤ 3T. A 6 by 4 rectangle needs at least 48 marks, so its 8 by 6 enlargement contains at least 16 towers. This is a lower bound for that region. It does not assert that 16 towers suffice to cover the region on their own.

For an m by m inner window, the tower fraction in the enlarged region is at least (1/6)·(m/(m+2))². This tends to 1/6. For the authors’ actual octagon patch Pₙ, with n ≥ 2, the completely contained (2n−1) by (2n−1) box of small squares includes the one-square enlargement of a (2n−3) by (2n−3) box. Hence 3|A ∩ Pₙ| ≥ 2(2n−3)². The octagon patch has |Pₙ| = 8n(2n+1) vertices. Dividing and taking a lower limit gives at least 1/6, with or without periodicity. Combined with the published example, the least attainable limiting density is exactly 1/6.

### What was verified

The review archive in the editable source contains the Lean 4.19.0 proof. Ten Lean modules were freshly compiled for this film. The theorem `Broadcast1485.exact_density_3_2 : IsLeast feasibleDensity3 (1/6)` uses the reconstructed four-port graph, one- and two-edge neighborhoods, charging, finite-window counting and limits on the centered octagon patches. Its lemma `ratio_lower3` proves the patch fraction is at least 1/6 − 1/n for every covered placement and every n ≥ 2. That inequality also implies the liminf statement. Lean’s witness of equality has three classes. The six-class published witness shown in the film is separately verified in `model.py`. The final theorem’s axiom report lists propext, Classical.choice and Quot.sound.

The literature check covered the published article, the preprint and the equivalent 2-disjunctive domination wording. For a vertex outside the tower set, the reception rule says it has a neighboring tower or at least two towers at distance two. General disjunctive-domination bounds and the ordinary infinite square grid concern different bounds or graphs. The check found no earlier proof of this exact lower bound on the square–octagon tiling. That search cannot establish global priority. The film addresses the (3,2) case only. [Disjunctive domination in graphs](https://doi.org/10.2989/16073606.2014.894688) · [Broadcasts on the infinite square grid](https://doi.org/10.1016/j.dam.2018.08.009)
