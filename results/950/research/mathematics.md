# One triangle and an even number of hexagons

Join one triangle and 2k hexagons at a single vertex, the hub. All other vertices are distinct. For k ≥ 1 there are q = 12k + 3 edges. A graceful labeling assigns different integers from 0 through q to the vertices. On the edges, the absolute differences of the endpoint labels must give 1 through q exactly once.

## Four hexagons

Read each row clockwise and connect the final vertex back to 0. Every 0 represents the same vertex. Vertical bars in the table separate the vertices from the edge differences.

Blade     Vertices from the hub       |  Differences in the same order
Triangle  0, 12, 17                   |  12, 5, 17
Blue 1    0, 1, 14, 8, 4, 20         |  1, 13, 6, 4, 16, 20
Blue 2    0, 2, 16, 9, 6, 21         |  2, 14, 7, 3, 15, 21
Gold 1    0, 24, 13, 22, 3, 26       |  24, 11, 9, 19, 23, 26
Gold 2    0, 25, 15, 23, 5, 27       |  25, 10, 8, 18, 22, 27

There are 23 vertices. The unused vertex labels are 7, 10, 11, 18 and 19. Every one of those numbers occurs as an edge difference.

## Vertex formulas for all k ≥ 1

Give the triangle the cyclic labels (0, 5k + 2, 7k + 3). For each i from 0 through k − 1, read the two hexagons in this order, closing each cycle at 0.

Blue   (0, i+1, 5k+4+2i, 3k+2+i, k+2+2i, 8k+4+i)
Gold   (0, 10k+4+i, 5k+3+2i, 9k+4+i, k+1+2i, 11k+4+i)

In ascending order the distinct vertex labels occupy {0}, [1,k], [k+1,3k], [3k+2,4k+1], {5k+2}, [5k+3,7k+2], {7k+3} and [8k+4,12k+3]. Square brackets include both endpoints. The fourth gold and blue vertices alternate in [k+1,3k]. The second gold and blue vertices alternate in [5k+3,7k+2]. The top interval consists of four adjacent runs of length k, starting at 8k+4, 9k+4, 10k+4 and 11k+4. The hub is used once. The formulas in each run are increasing with i, so no two different vertices receive the same label.

## Edge blocks

Number the edges clockwise from 1 to 6 starting at the hub. The last edge returns to the hub. The blue second edge, for instance, gives (5k+4+2i) − (i+1) = 5k+3+i. Here are all the inclusive ranges. In every range the values change by one per index step, up or down.

Edge   Blue differences      Gold differences
1      [1,k]                 [10k+4,11k+3]
2      [5k+3,6k+2]           [4k+2,5k+1]
3      [2k+2,3k+1]           [3k+2,4k+1]
4      [k+1,2k]              [7k+4,8k+3]
5      [6k+3,7k+2]           [9k+4,10k+3]
6      [8k+4,9k+3]           [11k+4,12k+3]

Read the rows below from left to right, then top to bottom. B means blue and G means gold. The number after each color is the edge position.

From 1 through 2k              B1 B4           then triangle 2k+1
From 2k+2 through 5k+1         B3 G3 G2        then triangle 5k+2
From 5k+3 through 7k+2         B2 B5           then triangle 7k+3
From 7k+4 through 12k+3        G4 B6 G5 G1 G6

The triangle gives 5k+2, (7k+3) − (5k+2) = 2k+1, and 7k+3. It fills the three missing numbers exactly once. Together the differences are precisely the integers from 1 through 12k+3.

## Published comparison

A. H. Alkasasbeh, D. Dyer and J. Howell, “Graceful Labellings of Variable Windmills Using Skolem-type Sequences,” Ars Combinatoria 159 (2024), §6, Theorem 20 and Table 11.
https://doi.org/10.61091/ars159-11
Latest arXiv version of this paper, §6, Theorem 6.3 and the open-range comment that follows.
https://arxiv.org/html/2112.04265v1#S6

Theorem 20 treats windmills with t triangles and h hexagons under h ≤ 2t+1. It gives graceful or near-graceful labelings according to the parameters in Table 11. For t=1 the hypothesis gives h≤3. At h=2 the table gives a graceful labeling. The four-hexagon example and larger even counts lie outside that hypothesis. The construction here applies to this particular family with one triangle and positive even h. The comparison establishes the gap with this specific primary source. Priority remains provisional.

A related construction attaches many triangles to a gracefully labeled base graph. Its Langford sequence requires at least 2m+1 added triangles for a base of m edges, so attaching a single triangle to the 6h-edge base is outside those hypotheses. A. H. Alkasasbeh, D. Dyer and N. Shalaby, arXiv:2006.16396v2, Theorems 2.4 and 4.3.
https://arxiv.org/html/2006.16396v2#S4

## Exact Lean scope

The source file Windmill950.lean uses Lean 4.36.0 and only imports Init. The formal vertex type has one hub, two private triangle vertices, and five private vertices on each blue and gold hexagon for every i in Fin k. The edge type and endpoints explicitly give the three triangle edges and six closing-cycle edges on each hexagon.

Windmill950.allPairs proves the displayed labeling is graceful on these explicitly defined graphs for every natural k, including all positive k. It gives injectivity and the bound 12k+3, positive in-range edge differences, and existence and uniqueness of an edge with each required difference. Windmill950.registered packages the statement for even h ≥ 4. Both the general theorem and this wrapper were replayed from source. No unproved placeholders occur in the source. The axiom report lists propext, Classical.choice and Quot.sound. This checker run concerns the explicit graph family and its formulas.

Lean source SHA-256
a7f91016d3ee6248d7b36ef2bd7da2943e0097aa4bda5a1694354c09c998b7a0
