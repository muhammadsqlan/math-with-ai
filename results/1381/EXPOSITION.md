# A dip in the counts of maximal matchings

This exposition comes from the written explanation accompanying the research record.

When matching counts dip

Here are four vertices in a row. How many edges can we choose before we get stuck? Choose the middle edge. A matching allows each vertex to belong to at most one chosen edge. Try either remaining edge. Both touch a vertex we already used, so the middle edge alone is maximal. Now start over and choose the two outer edges. They cover all four vertices, so this matching is maximum. On this path there is one maximal matching of size one and one of size two. Now count by size on a larger graph.

What would one peak mean? Call the count at size k “m sub k.” Could these counts rise to a peak and then fall? Ties are allowed. A sequence that goes up and then down in this way is called unimodal. Došlić and Zubac asked if every graph has that property. A fall followed by a rise would rule it out.

One graph, two kinds of vertex

Start with circles that have no edges between them. They form an independent set. On the right, join every square to every other square. A group joined this way is called a clique. Connect every circle to every square. The full graph follows these same rules with 62 circles and 227 squares.

The test for being maximal

Look at the uncovered vertices. If two share an edge, we can add it without touching our matching. Conversely, an edge we could add would need two free endpoints. So a matching is maximal exactly when no two free vertices are adjacent. Several circles can stay free together. A free square, however, is adjacent to every other vertex, so it must be the only one.

Count the uncovered vertices

There are 289 vertices. Each edge covers two, so k chosen edges leave 289 minus twice k free. The last three possible sizes are 142, 143, and 144. They leave five, three, and one vertex free, respectively. Fix five particular circles to leave free. The other 57 circles must each take a different square partner. That leaves 170 squares to pair among themselves. Call the number of completions C. It is positive because those squares can be paired.

A counting trick you can reverse

How does C change when two specified circles, X and Y, also need partners? Keep their labels fixed. Choose any square in a square-to-square pair. Send it to X, and send its former partner to Y. Reverse the move by rejoining the square partners of X and Y. The square that was attached to X tells us exactly which square we chose. Either end of each of 85 pairs can be chosen. That gives 170 times C completions for any specified three free circles. Do this once more. Now 168 squares are paired internally.

A specified single free circle gives 168 times 170 times C completions.

The first two counts

At size 142, choose five of the 62 circles to leave free. Their order does not matter. Five ordered picks count each set five factorial times. Divide by that factor to get 6,471,002 sets. Each set contributes C. At size 143 there are 37,820 ways to choose three circles. Multiply by 170 completions in units of C. The result is 6,429,400. The count has fallen. What happens when only one vertex is free?

Where the extra case comes from

At size 144, a free circle gives 62 choices. There is also room for a single free square. To count free squares, start with one fixed free circle, marked with a star. The other 61 circles already have square partners. Choose an internally paired square to leave free. Break its pair and connect its old partner to the star. To go back, connect the star’s partner to the free square. This leaves the star free again, and recovers the original choice. There are 227 minus 61, or 166, possible squares to free in each starting matching.

The star stays fixed throughout this count. Add the cases. The last count divided by C is 62 plus 166, times 168 times 170. That equals 6,511,680.

A strict dip defeats every peak

Plot the three exact counts divided by the same positive number C. Dividing by C preserves their order. From 142 to 143 the count falls. From 143 to 144 it rises again. A peak at or before 143 forbids that last rise. A later peak forbids the earlier fall. Every possible peak is ruled out.

Two different questions

Došlić and Zubac also asked about log-concavity. In a positive sequence it is stronger than unimodality. Log-concavity asks each middle count squared to be at least the product of its neighbors. Graham gave a graph that fails this test while its counts still have one peak. Here the counts themselves fall and rise. This 289-vertex graph answers the unimodality question. The smallest possible example is undetermined here.

Sources

Tomislav Došlić and Ivana Zubac, Counting maximal matchings in linear polymers. Ars Mathematica Contemporanea 11 (2016), 255–276, section 8, p. 275. https://doi.org/10.26493/1855-3974.851.167 Peter Graham, Counts of maximal matchings in a graph need not be log-concave. November 2026 preprint. Theorem 1 and Table 1. https://hexagonmath.org/2611.00863v1

Exact comparison

Let C count the completions for five specified free left vertices. C = 227! / (2^85 × 85!). It is positive. m_142 = 6,471,002 C; m_143 = 6,429,400 C; m_144 = 6,511,680 C. The graph has 62 independent vertices joined to a clique on 227 vertices.
