# Nine wild edges suffice for every minimum proper coloring of K₁₃ and K₁₄

For every proper edge coloring of the complete graph on 13 or 14 vertices using the minimum number of colors, the wild number is **9**. This is a local, computer-assisted proof. The key finite lemma has two separate implementations and the completeness of its graph input is checked. A second result below proves the predicted value for the standard round-robin coloring for every order.

Dawkins, Nappo, Tong and Zimbizi define the wild number as the minimum number of edges one can add to every color class so each resulting spanning graph is connected. Their paper proves the lower bound ⌊4⌈n/2⌉/3⌋. Repository contributor @aadrianvv reduced orders 13 and 14 to a nine-point problem called A13. I use that reduction, rederive its hypotheses here, and give a different finite argument for its missing step. The group’s large-order result and this work have separate proofs. [Original paper](https://arxiv.org/abs/2610.22142) · [Contributor’s reduction, §4](https://github.com/1337isnot1337/solved-conjectures/blob/541ef05841df9fcdd8cf4e9a0d6aa6a6ae1fa483/results/wild-number-complete-graphs/continuation/attempt3/REPORT.md)

## 1. The nine-point matching lemma

Let B be a family of forbidden triples on nine points. Assume all four bounds below.

- There are at most 35 forbidden triples.
- Each point belongs to at most 19 of them.
- At most one point belongs to more than 16 of them.
- Each seven-point subset contains at most 27 of them.

Then the points partition into three triples, all outside B.

**Finite proof.** Write H for the allowed triples and suppose no such partition exists. At least 49 triples are allowed. Of the 280 partitions into three triples, each contains at most two allowed triples. Each allowed triple is in 10 partitions, so |H| ≤ 56. A point v of minimum H-degree has degree ℓ between 9 and 18, since each point is in 28 possible triples and the average H-degree is |H|/3.

On the eight other points form an ordinary graph L with edge xy precisely when vxy is allowed. It has ℓ edges. Its isomorphism type suffices because all hypotheses are invariant under relabeling. For each possible L, the only choices remaining are which of the 56 triples avoiding v to allow. Two disjoint triples A and C on those eight points conflict precisely when the two leftover points form an edge of L. Allowing both would give a partition with the allowed triple through v. Thus the allowed triples away from v must be an independent set in this conflict graph. Conversely, an independent set gives precisely a triple system with no allowed partition for this fixed L.

Enlarging the independent set to a maximal one can only decrease the number of forbidden triples, every forbidden degree, and every forbidden seven-set count. It also preserves v as a minimum-degree point because its own degree stays fixed. It suffices to test independent sets of size at least 49−ℓ with these conditions.

| Exhaustive check | Result |
|---|---:|
| Isomorphism types of graphs on eight vertices | 12,346 |
| Types with 9 through 18 edges | 11,072 |
| Types admitting a counterexample | 0 |
| Labeled graphs recovered by the input audit | 268,435,456 = 2²⁸ |

The C++ program branches on including or excluding a vertex of the conflict graph. A matching of size s among the remaining candidates forces at least s exclusions. It also prunes when even selecting every remaining candidate cannot satisfy a degree bound. When all remaining candidates are mutually compatible, it tests their union with the selected set, including all seven-point bounds. It visited 100,036 nodes. The Python program instead enumerates maximal cliques in the compatibility graph, with a greedy coloring upper bound. It passed two positive controls. Allowing 35 forbidden triples inside a seven-set admits the system of allowed triples meeting two designated vertices. Relaxing the second-largest forbidden degree to 19 admits the system of allowed triples meeting a designated five-set at least twice.

The input came from Brendan McKay’s graph collection. A third program assigns each input a canonical label by color refinement and enumeration within color classes. It verifies pairwise nonisomorphism and counts automorphisms. For **each** edge count e, the sum of 8! divided by the automorphism counts equals C(28,e). This proves completeness of the specific input used. [Graph collection](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) · [Input file](workings/graph8.g6) · [Catalogue audit](workings/check_links.py) · [Python proof](workings/nine_points.py) · [C++ proof](workings/blocker.cpp)

## 2. Why these hypotheses hold in every coloring of K₁₃

Each of the 13 colors pairs up 12 vertices and misses a unique vertex. Each vertex misses exactly one color, so name the colors after their missed vertices. A set is closed for color u if the involution that exchanges the ends of its matching edges and fixes u preserves that set.

Choose a four-set D whose six edge colors are distinct and at most one of those colors is a vertex of D. Such a choice always exists. A repeated color in a four-set accounts for a pair of edges of that color, so there are at most 13·C(6,2) = 195 non-rainbow four-sets. Let k(D) count its internally named edge colors, with multiplicity. Summing over four-sets gives 78·10 = 780 because an edge together with its color names three distinct vertices and has ten choices for a fourth. At most 390 four-sets have k(D) ≥ 2. The two exclusions cover at most 585 of the 715 four-sets. Fix a surviving D and write W for its nine-point complement.

Forbid a triple X in W if either X or D∪X is closed for some color. If W is partitioned into allowed triples, no proper nonempty union of the resulting four blocks is closed for any color. Indeed, up to complementation every cut is represented by D, a triple, or D together with a triple. The set D is never closed. If it contained the fixed point of the color, its remaining three vertices could not pair up. Otherwise it would contain two edges of the same color, contrary to the choice of D. Connecting each block by a tree therefore makes the entire graph connected in every color.

To count forbidden triples, call a collection of triples a *fan* in this proof when they all consist of one center together with the edges of a matching on the other eight points. A fan has size at most four. At a point other than its center it contributes at most one to the forbidden degree.

- For a color u in W, the closed triples X are u together with a u-edge inside W. If no edge of D has color u, there are two such edges. Four vertices of D require distinct partners in W, so no closed D∪X is possible. If one edge of D has color u, there are three such edges in W. The two remaining vertices of D have two partners in W, and these partners together with u form the only additional forbidden triple from this color. All four triples form one fan centered at u.
- For a color d in D, a closed triple inside W is impossible because a closed odd set must contain the fixed vertex d. If D has no d-edge, the three other vertices of D have three partners in W. These give a single possible X with D∪X closed. If D has a d-edge, just one vertex of D still needs a partner w in W. The possibilities for X are w together with one of four disjoint d-edges in W. These form an extra fan centered at w.

If k(D)=0, this gives six fans of size four, three of size two, and four individual triples, totaling at most 34. If k(D)=1, it gives five W-centered fans of size four, four of size two, one extra fan of size four, and three individual triples, totaling at most 35. Duplicates only reduce the counts.

At any point the nine W-centered fans together contribute at most 4+8 = 12. In the first case the four individuals raise the bound to 16. In the second case the three individuals and the extra fan raise it to at most 16 away from the extra center and 19 at that center. On any seven points each fan centered there contributes at most three triples because its pairs are disjoint. Other fans contribute zero. The maximum is at most 7·3+4 = 25 in the first case and 7·3+3+3 = 27 in the second case. These are all the hypotheses of the lemma.

There are four blocks, so their spanning trees use exactly 13−4 = **9** wild edges. The lower bound is 9. For a minimum proper coloring of K₁₄, remove any vertex. The 13 perfect matchings restrict to a minimum proper coloring of K₁₃. Restore the vertex and its edge of each color. That edge attaches it to the connected 13-vertex graph for that color. The same nine wild edges suffice, and the lower bound is again 9.

## 3. The standard cyclic coloring at every order

For odd n, use vertices in ℤ/nℤ and color u given by the reflection x ↦ 2u−x, whose fixed point is u. For even n, add one vertex to the construction at n−1 and join it to u with color u. In this particular coloring the wild number equals the proposed formula for **every n ≥ 3**.

For odd n write n=3m+d, 0 ≤ d ≤ 2. The case n=3 is immediate. The construction below partitions the vertices into exactly m blocks. For d=0 put k=m−3, and for d=1,2 put k=m−1. Use the k triples {3i,3i+1,3i+5} for 0 ≤ i < k. Complete the partition with the following blocks, writing z=3k.

| d | Remaining blocks |
|---|---|
| 0 | {2,z,z+3}, {z+1,z+4,z+6}, {z+5,z+7,z+8} |
| 1 | {2,z,z+1,z+3} |
| 2 | {2,z,z+1,z+3,z+4} |

The listed sets cover every vertex once, including the cases k=0. It is enough to show that no nonempty proper union of blocks is preserved by a reflection. By taking its complement when necessary we can assume the block containing vertex 2 is excluded.

Encode such a union by its binary membership word w on vertices 0 through n−1. If bᵢ records whether ordinary block i is selected, the first 3k letters are the concatenation of (bᵢ,bᵢ,bᵢ₋₁), with b₋₁=0. In the tail, position z+2 carries the last ordinary bit, or 0 when k=0. All other tail letters are the membership bits of their indicated blocks. The bit for the block containing vertex 2 is 0. Require at least one 1 and require n odd.

A word is invariant under a circular reflection x ↦ h−x precisely when it is the concatenation of two ordinary palindromes, allowing an empty palindrome. For 0 ≤ h < n split it after position h. The two intervals are each reversed by this reflection. Conversely, splitting after any palindrome prefix gives that reflection modulo n.

The code constructs a finite automaton for the specified membership words. At an ordinary block boundary its state stores the preceding bit, whether any 1 has appeared, and the parity of the number of ordinary blocks. It either emits another three-letter block or emits the prescribed tail and stops. The tail enforces odd total length and a nonempty union. To check *every* length, take the least relation P on states containing every diagonal pair and every single-letter transition and closed under wrapping a related path in two equal letters. By induction on palindrome length, P is exactly the set of state pairs connected by a palindrome. Acceptance of two palindromes would require some state s with both (start,s) and (s,finish) in P. The exhaustive fixed-point computations give the following counts.

| d | States | Labeled transitions | Pairs in P | Possible intermediate states |
|---:|---:|---:|---:|---:|
| 0 | 77 | 98 | 900 | 0 |
| 1 | 46 | 55 | 465 | 0 |
| 2 | 47 | 56 | 480 | 0 |

This excludes a disconnected color at every odd order. A tree per block uses n−⌊n/3⌋ edges, equal to the paper’s odd-order lower bound. Adding one vertex as above gives the even orders since the lower bound is the same for n−1 and n when n is even. I also directly checked connectivity for every color at every odd order from 3 through 501. The all-orders conclusion comes from the finite-state proof. [Automaton construction and fixed point](workings/tail_search.py) · [Direct connectivity and replay](workings/verify_workings.py)
