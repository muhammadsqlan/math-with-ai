# A saturated 25-vertex core in a Ramsey graph

This exposition comes from the written explanation accompanying the research record.

Seventeen Places

Ramsey (5,5) • A fixed 25-vertex core What makes five dots a clique? Join every pair of these five dots. How many lines do you draw? Four lines meet each dot. Five times four counts each line twice. Divide by two. All ten lines are red, so these dots form a red clique. Ten blue lines also make a clique. We want to avoid both kinds.

Keep 25 of the 42 vertices

Here is a known coloring that succeeds on 42 vertices. Each square records the color between two vertices. The diagonal is empty. Keep the 25 labeled vertices shown here. Keep every color between them. Erase the other 17 vertices. Could 18 new ones fit around this core?

The choices for one new vertex

Call a new vertex X. Its pattern gives one edge color for each core vertex. For a real example, let X copy vertex 2 from the catalogue. Read the grid in rows. The edge to zero is blue. The edge to five is red. All 25 choices work together. We can see why by looking for groups of four. When does a single pattern fail? Look at zero, five, six and nine. All six lines between them are red. Vertex X joins five, six and nine in red. Just one line is missing. The line from X to zero is blue. These five vertices escape a red clique.

In general, four red neighbors joined entirely in red would make a red five. Apply that test in both colors. This pattern passes every group of four. Across all patterns, exactly 3,200 pass. The checker lists every one. Can two outside vertices coexist? Now try two outside vertices, X and Y, both using that same valid pattern. They both reach the red triangle on five, six and nine with red lines. Color X Y red. Count the red lines. Three inside, six across, one between. That makes ten. Those five vertices make a red clique.

Try blue instead. Both vertices reach a blue triangle on zero, one and fifteen. A blue X Y closes a blue five. Neither edge color lets these copies coexist. Group the patterns by incompatibility The certificate places the 3,200 patterns into 17 classes. Pick any two patterns in one class. They can be different. Their common red neighbors contain a red triangle. Their common blue neighbors also contain a blue triangle. The triangles can change with the pair. Either color on X Y still makes five.

The checker verifies 798,906 within-class pairs, including repeats.

Why eighteen cannot fit

So each class can supply at most one outside vertex. Even if all 17 classes are used, they hold only 17 vertices. An eighteenth must share a class. We just saw why that forces a clique. Add the 25 core vertices. The largest possible total is 42. The original catalogue coloring reaches 42. The limit for this core is exact. What remains open? Any 43-vertex example must avoid this particular core and its color reversal. A different 25-vertex core could behave differently. When must every coloring have five vertices with all ten edges one color?

The known bounds are 43 through 46. The unrestricted question stays open.

The data behind the diagrams

Geoffrey Exoo established the lower bound. The graph data come from Brendan McKay’s catalogue. McKay and Radziszowski studied local extensions. Angeltveit and McKay proved the upper bound. The source bundle includes the exact core, the class assignments and the checker.

Diagram key and references

The complete graph colors every pair red or blue. A monochromatic five-clique has ten edges of the same color. A coloring is safe here if neither color contains such a clique. The seed is graph 0 in McKay’s r55_42some.g6. Graph6 uses zero-based labels here. Red means an edge in the graph file. Blue means its complement. The 25 core vertices, in grid order, are 0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25, 27, 33, 34, 38, 40. Catalogue vertex 2 reaches 5, 6, 7, 9, 13, 19, 20, 21, 22, 33, 38, 40 in red. It reaches every other core vertex in blue. With the lowest bit corresponding to the first core label, the red mask is 0x1a788b8. The red triangle illustrated is 5, 6, 9. The blue triangle is 0, 1, 15.

The 17 class sizes in certificate order are 132, 83, 235, 76, 1084, 146, 335, 70, 14, 284, 261, 141, 94, 95, 57, 19 and 74. They sum to 3,200. For each class of size m, the checker examines m(m+1)/2 unordered pairs including two copies of one pattern. The total is 798,906. Each such pair has both a common red triangle and a common blue triangle, with all incidences to the two outside vertices of the corresponding color. A safe extension uses at most one outside vertex in each class. The seed attains 25 + 17 = 42.

The exact-core statement concerns induced copies, preserving the color of every pair. The reviewed earlier papers establish other closure and gluing results. We found no statement of this specific 25-vertex obstruction in those sources. The certificate proves no bound on graphs that avoid this core and its color reversal.

Catalogue and seed

Brendan D. McKay, Ramsey graphs. https://users.cecs.anu.edu.au/~bdm/data/ramsey.html Literal graph data. https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6

Earlier work

Geoffrey Exoo, A lower bound for R(5,5) (1989). Brendan D. McKay and Stanisław P. Radziszowski, Subgraph Counting Identities and Ramsey Numbers (1997), section 4, on local augmentation, regrowth and search. https://users.cecs.anu.edu.au/~bdm/papers/r55.pdf Vigleik Angeltveit and Brendan D. McKay, R(5,5) ≤ 48, introduction, reporting Lieby and McKay’s 37-vertex overlap result. https://arxiv.org/html/1703.08768#S1 Vigleik Angeltveit and Brendan D. McKay, R(5,5) ≤ 46, for the gluing proof and the current bounds. https://doi.org/10.1002/jgt.70029
