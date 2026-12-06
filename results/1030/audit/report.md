# Height three ball and water sorting proof and Lean source

**No fixed number of empty bins suffices at height three.** For every K there is an opening with n full bins, K empty bins, and exactly three balls of each of n colors that cannot be sorted by ball moves or water pours. The unconditional Lean theorem below proves this statement. The counting argument also gives the stronger asymptotic conclusion k(n,3) = Θ(n) by a separate written proof.

# The published question

Ito et al. define k(n,h) as the minimum number of empty capacity-h bins that guarantees a solution for every opening with n full bins. They allow color multiplicities divisible by h. Their Figure 10(a) gives a nine-bin height-three opening that fails with two empty bins. Section 6 asks whether the threshold at fixed height, especially three, can be independent of n. The result above answers that boundedness question even with three copies of every color. [FUN 2022, §6 and Figure 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol226-fun2022/LIPIcs.FUN.2022.16/LIPIcs.FUN.2022.16.pdf#page=17) · [Theoretical Computer Science, 2023](https://doi.org/10.1016/j.tcs.2023.114158)

# The counting obstruction

Use a finite bipartite incidence graph. Each bin has one neighbor in each of three disjoint color classes A, B, C. Each color has degree three. Fill each original bin, top first, with its incident colors [a,b,c]. For a set U of original bins, let N(U) be its set of incident colors.

A bin is pure when it is empty or all of its balls have the same color. Removing a top ball preserves purity in a pure source, and a legal deposit preserves purity in a pure destination. Adding a ball cannot make a mixed destination pure. Thus in one move at most the source becomes newly pure. A still-mixed original bin has exactly one of the shapes [a,b,c], [b,c], [b,b,c]. In particular the only color whose count in a mixed bin can exceed its opening count is its middle color b, and that happens only in the doubled form.

At a reachable snapshot let F be the r pure original bins and P the colors occurring in pure bins. There are at most K+r such colors. For every middle color of F absent from P, an initially occupied bin of F has lost a copy. Conservation gives a bin with a net gain of this color. It must be a still-mixed doubled-middle bin. Choose one such witness per missing middle color and let H be the chosen bins. Distinct chosen colors use distinct bins. F and H are disjoint, and s = |H| ≤ r.

Every top color of F ∪ H belongs to P. Otherwise at least one bin has lost that top color and no bin could have gained a copy. The same conservation argument puts every bottom color of F in P. The middle colors of F lie in P or among the middle colors of H. Thus all neighbors of U = F ∪ H lie in P, the middle colors of H, or the bottom colors of H. In particular

```math
|U|=r+s,\qquad s\le r,\qquad |N(U)|\le K+r+2s. \tag{1}
```

This count includes arbitrary staging moves between mixed bins. The supplied proof selects witnesses for all exposed middle colors of F. That also works. Choosing only witnesses with a net gain gives (1) using the full neighbor set.

Suppose the incidence graph has girth g and 0 < r with 4r < g. The subgraph consisting of U, all its color neighbors, and all its incidence edges is a nonempty forest. A cycle in it would have length at most 2|U| ≤ 4r. The subgraph has 3|U| edges and |U| + |N(U)| vertices. The forest inequality gives |N(U)| ≥ 2|U| + 1. Substitution in (1) gives K ≥ r+1.

A successful play goes from zero pure original bins to n and visits every integer between them. If K ≥ 1 and 4K < g, then n ≥ g/2 > K, so the snapshot r = K is compulsory and impossible. For K = 0 no first move exists. This proves the necessary bound K ≥ ⌈g/4⌉. The forest argument uses the strict inequality 4r < g. A published water pour moves a positive maximal run, possibly truncated by available space. Each unit of that run is a legal one-ball move at the instant it transfers. This deals with simultaneous units, partial pours and exact fills. [Published move rules and equivalence](https://arxiv.org/html/2202.09495v1#S2)

# Two high girth constructions

The edge-bit lift in the supplied proof works. Start with K₃,₃ and use its three right vertices as types. Replace u by (u,S), for subsets S of the current edge set. Traversing the lift of base edge e toggles precisely bit e. Each lifted vertex has one incident edge over each incident base edge, preserving both degrees and the three types. A simple cycle upstairs projects to a closed walk with no immediate reversal, including where its last edge meets its first. Every vertex in its edge support has at least two incident support edges. The support contains a cycle, hence at least g distinct edges. Every used edge is traversed an even number of times to restore its bit. Every upstairs cycle therefore has length at least 2g. Disconnected lifts cause no difficulty. Iteration gives a finite example with g > 4K for each K. The girth-doubling property of homology covers is classical. [Arzhantseva and Osajda, proof of Lemma 7.1](https://arxiv.org/pdf/1404.6807#page=23)

Lean proves existence independently with finite permutations. Put r = K+1 and take the points 0 through 4r. A sheet assigns a permutation to each possible labeling of the nine edges of K₃,₃ by permutations of these points. Traversing a base edge composes each sheet coordinate with its assigned permutation, using the inverse in the other direction. Each bin and color still has degree three. A nonbacktracking closed walk of length at most 4r would project to a word in the nine edges with distinct adjacent letters. For each letter, exchange positions t and t+1 wherever the letter occurs. Those transpositions are disjoint for a fixed letter, so this defines one of the cover's coordinates. In that coordinate the walk takes position 0 to its positive length, contradicting closure.

Lean also proves the graph-to-puzzle step. If a small nonempty bin set has no bin with two private neighboring colors, every bin in it has two different shared colors. Continue from one bin through a shared color different from the incoming one to another bin of the set. A bin repeats within |U| steps, yielding a nonbacktracking return of length at most 2|U|. Hence a sufficiently high-girth graph allows removal of a bin with two private colors at each stage. Induction starting with three colors at a singleton gives |N(U)| ≥ 2|U|+1.

# A linear worst case

Let n be a multiple of three. Give each of the three types n/3 colors. Independently for each type, partition the n bins uniformly into labeled triples. A bin gets the label of its triple at that layer. Every color occurs exactly three times. Write δ = 2⁻³⁶.

For a fixed set X of x bins and a fixed set Y of y colors, let yⱼ be the number of colors of type j in Y. Represent each layer by a uniformly random bijection of bins to n labeled slots, three per color. The x slots of X are sampled without replacement. Their probability of belonging to the 3yⱼ selected slots is at most (3yⱼ/n)ˣ, including zero probability when the slots run out. Independence of the layers and the arithmetic–geometric mean inequality give

```math
\Pr[N(X)\subseteq Y]\ \le\ \prod_{j=1}^3(3y_j/n)^x\ \le\ (y/n)^{3x}.
```

For 1 ≤ x ≤ δn put y = ⌊7x/4⌋. A neighborhood of size at most 7x/4 is contained in some Y of size y. Since x ≤ y ≤ 7x/4 ≤ n, the usual binomial estimate and a union bound give

```math
\binom nx\binom ny(y/n)^{3x}\ \le\
 \left[e^{11/4}(7/4)^3(x/n)^{1/4}\right]^x.
```

The constant in square brackets before the factor (x/n)¹ᐟ⁴ is less than 216, and δ¹ᐟ⁴ = 1/512. Summing over x gives at most the geometric series with ratio 216/512, starting at exponent one. Its sum is strictly less than one. Therefore a single balanced opening satisfies |N(X)| > 7|X|/4 simultaneously for all these X.

Take r = ⌊δn/2⌋ > 0. A successful play reaches r, and its set U from (1) has r ≤ |U| ≤ 2r ≤ δn. Thus K+r+2s > 7(r+s)/4. Rearranging gives 4K > 3r−s ≥ 2r, so K > r/2.

For general n, use n₀ = 3⌊n/3⌋ and append d = n−n₀ ≤ 2 full monochromatic bins in distinct fresh colors. Delete the fresh balls from every position of a purported solution and skip their moves. Each original ball move remains legal, and the projected opening has K+d empty bins. Therefore the additive cost of padding is at most two. Together with the published upper bound, this gives, for all sufficiently large n,

```math
2^{-38}n-3 < k(n,3)\ \le\ \lceil 2n/3\rceil,\qquad k(n,3)=\Theta(n).
```

The upper bound is Ito et al.'s Theorem 16. The lower bound here establishes the order of growth. Its constant is conservative. The exact threshold and the optimal asymptotic constants remain undetermined. [Published upper bound](https://arxiv.org/html/2202.09495v1#S5)

# A reproducible finite example

Use the 272 affine transformations g(x)=ax+b over the field of 17 elements, with a nonzero. Bins are pairs (i,g) with i in {0,1,2}, and colors are pairs (j,g) indexed by the same three values. From bin (i,g), use color (j,g ∘ Mᵢⱼ) in stage j. In the checker below the pair (a,b) denotes x ↦ ax+b. The adjacency list has 816 bins, 816 colors and 2,448 edges. Breadth-first search from every vertex gives girth 14. This board needs at least four spares. The calculation establishes its girth. Inequality (1) supplies the puzzle conclusion.

```python
from collections import deque

p = 17
one = (1, 0)
M = [[one, one, one], [one, (9, 0), (11, 13)], [one, (4, 5), (11, 4)]]
group = [(a, b) for a in range(1, p) for b in range(p)]
n = 3 * len(group)
def idx(i, a, b):
    return i * len(group) + (a - 1) * p + b

adj = [[] for _ in range(2 * n)]
for i in range(3):
    for a, b in group:
        u = idx(i, a, b)
        for j, (c, d) in enumerate(M[i]):
            v = n + idx(j, a*c % p, (a*d+b) % p)
            adj[u].append(v)
            adj[v].append(u)
assert all(len(set(row)) == len(row) == 3 for row in adj)
assert all({(v-n)//len(group) for v in adj[u]} == {0, 1, 2} for u in range(n))
best = 2*n+1
for root in range(2*n):
    depth = [-1] * (2*n)
    parent = [-1] * (2*n)
    depth[root] = 0
    queue = deque([root])
    while queue:
        u = queue.popleft()
        if 2 * depth[u] >= best:
            continue
        for v in adj[u]:
            if depth[v] == -1:
                depth[v] = depth[u] + 1
                parent[v] = u
                queue.append(v)
            elif v != parent[u]:
                best = min(best, depth[u] + depth[v] + 1)
print(n, len(adj), sum(map(len, adj))//2, best)
assert best > 12
```

# Priority check

Ito et al. established the equivalence of the two puzzle rules, the universal upper bound and a lower bound depending on min(n,h). That lower bound stays bounded at h = 3. Their nine-bin counterexample settles K = 2. These are prior results. The additional claim examined here quantifies over every K at fixed h, and the strengthening gives a linear lower bound in n. [Published problem and example](https://arxiv.org/html/2202.09495v1#S6) · [General bounds](https://arxiv.org/html/2202.09495v1#S5)

In June 2020, antkam exhibited a height-four obstruction and explicitly suggested that sparse coincidences between layers might defeat any fixed number of spares. That conceptual precursor deserves credit. Olivier Roche's affirmative construction assumes every layer contains each color once. Ruangwises's protocol verifies knowledge of a solution for a given instance. Althaus et al. study colored destination tubes, and Gurski, Rethmann and Wanke study removing items to separate pallets. None of these results establishes the height-three quantifiers under the matching-top move rule. [2020 discussion](https://math.stackexchange.com/questions/3699265/does-ball-sort-puzzle-always-have-a-solution) · [Ruangwises](https://arxiv.org/abs/2302.07251) · [Althaus et al.](https://doi.org/10.1609/socs.v18i1.35971) · [FIFO stack-up](https://arxiv.org/abs/1307.1915)

The public search through December 1, 2026 covered arXiv, scholarly title and citation searches, indexed Zenodo, OSF, HAL and TrueTuring records, the Math and Puzzling Stack Exchange discussions, and the Hexagon catalog. All 22 cursor pages of Hexagon titles and abstracts were checked for 17 English phrases, including ball sort, water sort, sorting balls, empty bins, spare tubes and their common variants. Recent public solver reports include finite examples and measurements of move counts. No earlier proof of fixed-height-three unboundedness or of its linear rate surfaced. Indexing gaps, non-English terminology and unpublished work leave priority provisional. [Hexagon catalog](https://hexagonmath.org/search?per_page=100) · [arXiv ball-sort search](https://arxiv.org/search/?order=-announced_date_first&query=%22ball+sort%22&searchtype=all) · [October 2026 solver study](https://orbalchemy.com/is-every-ball-sort-puzzle-solvable) · [November 27, 2026 level study](https://colorpuzzles.org/guides/color-puzzle-difficulty-data/)

# Lean source and replay

`Water.height_three_negative` gives the balanced counterexample for each K. `Water.no_uniform_spares` proves the negation with general multiplicities divisible by three. Both use `Fin (n+k) → List (Fin n)` boards, with the head at the top and the first n bins full. `Water.Voltage.no_return` and `Water.finite_designs` discharge the graph existence input. `Water.ball_of_water` serializes every maximal pour. The boundedness result has no remaining written hypothesis. For the linear refinement, Lean checks the deterministic seven-quarters implication. The random-partition existence estimate, the rounding and padding to arbitrary n, and the use of Ito et al.'s upper bound are the written inputs.

Copy the following block into `HeightThree.lean` and run `lake env lean -j 1 HeightThree.lean` in a mathlib checkout at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0 (`6caaee842e94`). The checked UTF-8 file has 940 lines, 41,383 bytes and ends with a newline. Its SHA-256 is `210e1e38f342314c04e62edb025e2052c0fb9694fd72f1468e760dd9fae007db`.

The independent replay exited 0. The axiom printouts for the unconditional theorems contained only `propext`, `Classical.choice` and `Quot.sound`. The run used one CPU, niceness +18, a 65-second CPU cap, a 75-second wall limit and a 5.5 GiB address-space cap. Elapsed time was 11.41 seconds, with peak resident memory of 1,412,816 KiB. The audited shared `results/1030.md` had SHA-256 `c20327adfd5fe044a136b5dfc26f7cfd1a53dcac0d6308e51401b50a9933c418`.

[HeightThree.lean](HeightThree.lean)
