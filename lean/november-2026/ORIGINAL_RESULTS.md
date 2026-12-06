# Three conjecture attempts

**25 November 2026.** The strongest result is a computer-assisted proof that the wild number is 9 for **every** minimum proper coloring of K₁₃ and K₁₄. A separate construction settles the standard cyclic coloring at every order. The multigraph denominator question has an elementary affirmative answer. The stronger simple-graph version and the general 1/3–2/3 conjecture remain unresolved in this work. These results were developed and checked locally. Priority and external mathematical review remain unverified.

| Target | Outcome of this investigation |
|---|---|
| Complete-graph wild number | All minimum proper colorings at n=13,14. The standard cyclic coloring at every n≥3. The general-coloring gap left by these results and the repository’s large-order argument is 15≤n≤154. |
| Upper-half denominators of the circular chromatic index | Every denominator q>2 occurs in a multigraph. For simple graphs, a specific smallest-order construction strategy is impossible for q=6. |
| 1/3–2/3 balance for partial orders | Exact verification for every one- and two-point extension of a fixed extremal 14-point order, including 57,785 labeled width-four extensions. |

## Wild number

The [complete proof](WILD_PROOF.md) derives the needed nine-point statement, explains the exhaustive checks and supplies a separate proof for round-robin colorings of all orders. The original conjecture and lower bound belong to Dawkins, Nappo, Tong and Zimbizi. The four-set reduction for orders 13 and 14 comes from @aadrianvv. The nine-point matching lemma and its use to finish that reduction are the work reported here. [Original paper](https://arxiv.org/abs/2610.22142) · [Repository’s continuation](https://github.com/1337isnot1337/solved-conjectures/tree/541ef05841df9fcdd8cf4e9a0d6aa6a6ae1fa483/results/wild-number-complete-graphs/continuation)

## Circular edge coloring

Mazák and Zrubák’s Problem 7 asks whether, for every integer q>2, some graph or multigraph of maximum degree Δ has circular chromatic index strictly between Δ+1/2 and Δ+1 with reduced denominator q. The stronger question here requires a simple graph. [Original statement, Section 8](https://arxiv.org/html/2603.08822v1#S8) · [Related simple-graph results](https://github.com/1337isnot1337/solved-conjectures/tree/541ef05841df9fcdd8cf4e9a0d6aa6a6ae1fa483/results/circular-index-upper-half-circulants)

**Multigraph construction.** On a cycle of length 2q+1 replace each edge by q−1 parallel edges. There are p=(2q+1)(q−1) edges and Δ=2(q−1). At cyclic position i use a fresh copy of the edge from 2i to 2i+1, reading vertices modulo 2q+1. This lists each edge copy once. Every window of q consecutive positions uses 2q distinct vertices, including windows across the end. Giving the edge at position i the color i/q on a circle of circumference p/q therefore works.

In any circular edge-coloring of circumference R, the edges whose colors fall in a half-open unit arc form a matching, of size at most q on these 2q+1 vertices. Integrating over all possible arc starts gives p ≤ Rq. The construction attains that lower bound, so the exact index equals Δ+1−1/q. It lies strictly in the requested interval and the numerator is −1 modulo q. Stepping by two around a single odd cycle is a known matching-order construction. The inference for the repeated cycle follows directly. [Brualdi, Kiernan, Meyer and Schroeder, Section 3](https://people.math.wisc.edu/~rbrualdi/cycmatch.pdf)

**What I could exclude for simple graphs.** On 13 vertices there is no simple graph admitting a cyclic list of p distinct edges in which each six consecutive edges are disjoint, for p=65, 71, or 77. Why these three numbers? If an example on 13 vertices with reduced denominator 6 attained the lower bound |E|/6 in the upper half, it would have |E|=p=6Δ+5. The handshake bound p≤13Δ/2 implies 10≤Δ≤12. In a (p,6)-coloring attaining that bound, every six-color window contains exactly six edges by averaging. Subtracting consecutive window counts gives equal class sizes six positions apart. Since p is coprime to six and there are p edges, each color occurs exactly once. An optimal rational coloring can be taken on the integer (p,6) grid, the standard finite-graph characterization of the circular chromatic number. Equivalently, any real coloring at p/6 can be put on that grid by multiplying all colors by six and rounding down, preserving the required separation on a circle of integer circumference p.

For the exhaustive search, fix the first six disjoint edges as six numbered pairs, leaving one spare vertex. As the oldest edge exits a window, the new edge must join the spare vertex to one of its endpoints. Reusing the exiting edge would duplicate it. In the first six replacements, the endpoints of each original pair are interchangeable up to the moment the pair exits, so one orientation per pair suffices. After that, branch over both choices, checking repeated edges and cyclic wraparound. The JavaScript search exhausted 79,244, 79,369 and 79,483 nodes respectively. The Python replay reconstructs the available vertices directly and found zero witnesses in all three cases. A restricted search on 13 vertices cannot exclude larger simple graphs or circular indices strictly above their matching lower bound. [Search code](workings/sequence_search.js) · [Second implementation](workings/verify_workings.py)

I also tried cyclic templates with more than one edge per color and local changes of the times at which vertices are available. Those searches did not yield an all-denominator simple construction.

## The 1/3–2/3 conjecture

For a finite partial order P, let b(P) be the maximum over unordered pairs of the smaller of the two order probabilities in a uniform random linear extension. The conjecture predicts b(P)≥1/3 whenever P admits more than one linear extension. Gupta’s order-14 census identifies the broken-rung ladder L₁₄,₁,₉ as an extremal 14-point order among orders that do not split as a nontrivial ordinal sum. Its balance is 254/725. Its two rails are the edges i→i+2, and the cross edges are i→i+3 for 0≤i≤10 except i=1,9. I kept this induced order fixed and allowed all relations to one or two new labeled points. [Gupta’s paper](https://arxiv.org/abs/2607.23926) · [Labeled diagram](https://github.com/agupta/gold-partition-conjecture/blob/main/paper/figures/fig-ladder.tex) · [Aires, Chan, Pak and Panova on the general bound](https://arxiv.org/abs/2609.30888)

| Points | Width | Labeled extensions | Lowest exact balance | Number attaining it |
|---:|---:|---:|---:|---:|
| 15 | 2 | 50 | 254/725 | 2 |
| 15 | 3 | 289 | 1219/3186 | 2 |
| 16 | 2 | 2,702 | 254/725 | 6 |
| 16 | 3 | 98,748 | 10/27 | 4 |
| 16 | 4 | 57,785 | 6713/17533 | 2 |

**Exhaustiveness.** A new point has a strict lower set D and strict upper set U among the current points. Enumerate every down-set and every up-set. Retain a pair if they are disjoint and every element of D is already below every element of U. These are exactly the transitive one-point extensions inducing the old order. Repeating the procedure once gives each labeled two-point extension exactly once since deleting the second new label recovers its unique first step. Isomorphic labeled outcomes may occur. Width is the maximum size of a set of mutually incomparable points.

**Exact probability calculation.** On states that are order ideals, count F(I), the ways to reach I, and B(I), the ways to complete I. On every allowed step I→I∪{y}, add F(I)B(I∪{y}) to the number of orders with x before y for each x in I. Each such order makes this step exactly once when y is placed. Divide by F(P) to get exact probabilities. For every pair the two counts summed to the total. Separate code explicitly listed all linear extensions of the base and selected extremal witnesses and reproduced their fractions. [One new point](workings/poset.py) · [Two new points](workings/two_points.py) · [Direct witness enumeration](workings/verify_workings.py)

Across 339 one-point and 159,235 two-point extensions the lowest balance was 254/725, about 0.350345. The six two-point width-two minimizers can be realized by placing both new points in a chain before or after the base, or one before and one after, counting labels. No tested extension goes below one-third. General finite orders can have very different induced suborders, and the universal conjecture remains open in these workings.

## Reproduce

From this directory run the following command. The checks use Python’s standard library and the included graph catalogue. Python assertions must be enabled.

```sh
python3 -B verify_workings.py --full
```

The audit reconstructs the link catalogue’s coverage, replays the nine-point lemma, verifies the infinite-family automata, checks explicit graph and poset witnesses and repeats both extension censuses. The alternative C++ enumeration can be compiled from [blocker.cpp](workings/blocker.cpp). It accepts the path to graph8.g6 and a fresh output path for candidate blockers. There were none in this run.
