# A perfect-matching criterion for triples on nine vertices

**Private manuscript for review · 26 November 2026**

**Theorem.** Let 𝐻 be a family of three-element subsets of a nine-element set. Suppose that

1. at least 49 triples belong to 𝐻,
2. every vertex belongs to at least nine members of 𝐻,
3. at most one vertex belongs to fewer than twelve members of 𝐻, and
4. every seven-element subset contains at least eight members of 𝐻.

Then three members of 𝐻 partition the vertex set.

In terms of forbidden triples, the four bounds are respectively 35 in total, 19 at a vertex, at most one vertex of forbidden degree greater than 16, and 27 inside a seven-set. There are 84 triples on nine vertices, 28 through a prescribed vertex and 35 inside a seven-set.

## Proof

Fix any vertex r. Its link is the graph on the remaining eight vertices in which xy is an edge precisely when rxy belongs to 𝐻. Let L be the list of these edges. Let W be the set of allowed triples that omit r. Two members of W complete a perfect matching precisely when they are disjoint and their two unused vertices form an edge of L. Call two such triples conflicting.

For a fixed L, start with all 56 triples that omit r as candidates. A hypothetical counterexample selects a subset W of them containing no conflicting pair. It must contain at least 49−|L| triples. For each of the other numerical conditions, count the contribution already made by the triples through r. The remaining candidates must be able to meet the balance. For the third condition one checks that, for each pair of distinct vertices, at least one has degree at least twelve. All these lower-bound tests are monotone as the candidate list grows.

The search pairs off disjoint *pairs of candidates* that conflict. Each paired couple can contribute at most one member to W. Unpaired candidates contribute at most one apiece. If this upper bound falls short of the required size, or if any numerical lower-bound test fails, the branch closes. Otherwise choose a candidate x with the largest number of conflicts. A choice that includes x excludes all its neighbors; a choice that omits x excludes x itself. The two resulting lists cover every independent selection. Running out of recursion fuel is defined to be inconclusive. Hence a successful refutation can never be caused by a depth cutoff. Lean proves this search implication for an arbitrary compatible selection and an arbitrary monotone set of numerical constraints.

It remains to cover every possible link. Begin with the empty graph on zero vertices. To extend an n-vertex representative, append a vertex and try all 2ⁿ neighbor masks. Each table entry names its resulting representative and gives the vertex permutation that takes it there. Lean checks the bounds, bijectivity and every adjacency of each permutation. Induction on n shows that the tables cover every labeled graph up to renaming. In the last step, the 1,044 representatives on seven vertices give 133,632 augmentations, leading to 12,346 representatives on eight vertices. The matching search succeeds on every one of the 12,346 link representatives. The theorem follows. This argument allows an arbitrary root and requires no minimum-degree-root choice.

## Application and credit

Dawkins, Nappo, Tong and Zimbizi conjecture that a known lower bound for the wild number of a minimum proper coloring of a complete graph is always attained. Contributor @aadrianvv reduced orders 13 and 14 to a concrete problem on nine vertices. The manuscript accompanying this package derives the four bounds above for the allowed triples after choosing a suitable four-set. A partition into allowed triples then yields a nine-edge set that connects every color. The nine-vertex theorem is the finite step in that argument. The public reduction and the original conjecture should be credited separately. [Original paper](https://arxiv.org/abs/2610.22142) · [Public reduction, §4](https://github.com/1337isnot1337/solved-conjectures/blob/541ef05841df9fcdd8cf4e9a0d6aa6a6ae1fa483/results/wild-number-complete-graphs/continuation/attempt3/REPORT.md)

## Computational disclosure

The proof and implementation were developed with OpenAI Codex. Finite case evaluations in the Lean 4.24.0 proof use `native_decide`, which trusts the Lean compiler. The generic search argument, the permutation-cover argument and the deduction of a perfect matching are proof terms. The certificate generator supplies data whose mathematical properties are checked in Lean. The separate Python and C++ approaches in the original workings provide independent computational checks. The report accompanying the sources records exactly which statements received formal verification.
