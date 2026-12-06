# Two Rows Reveal the Loop

## The claim

Take a rectangular grid three squares high and at least two squares long. A standard die tips across a shared edge at each move. A legal Hamiltonian cycle visits every square once, shows that square’s label on top and returns with all six face directions restored. If there is such a cycle, the top and bottom rows alone determine every undirected edge it uses. Traversing it backwards or changing the starting square preserves its edge set.

## Why the reconstruction works

Every vertical divider has exactly two used crossings. A tour visits both sides, switches sides with each crossing, and finishes on its starting side. The number of crossings is positive and even, and there are only three possible crossing edges.

Consider two adjacent squares on an outside row. A direct roll brings a different face to the top. If the link is absent, both squares need their vertical edge, because each must use two edges and has at most one other horizontal neighbor. The middle-row edge across this divider must also be present, by the two-crossings result. The die follows a three-step U between these outer squares, in either direction. Its original top face points inward on the first roll, stays pointed that way during the horizontal roll, and comes back on top on the third. Thus a pair with different numbers has a link, and a pair with equal numbers has a gap.

Apply the comparison on both outside rows. Complete each divider to two used edges to recover the middle horizontal links. Give each outer square degree two to recover its unique possible vertical link. These steps determine every edge for any legal loop. The theorem is conditional on existence and applies to height three. Wider counterexamples are known.

## Replay the film’s example

Columns are numbered 1 through 6 from left to right. “Down” points toward the bottom row of the page.

Top:       1 4 6 3 3 2
Middle:    5 5 1 5 1 1
Bottom:    6 4 4 2 3 5

The crossing pairs from left to right are top and bottom, top and middle, top and bottom, middle and bottom, top and bottom. The top-to-middle links occupy columns 1, 4, 5 and 6. The bottom-to-middle links occupy 1, 2, 3 and 6.

Start at the upper left with up 1, down 6, north 5, south 2, west 4 and east 3. The 18 moves, with E right, S down, W left and N up, are EEESENESSWWWNWSWNN. The program in example.py checks the board, distinct cells, matching top faces, closure in all six directions and exact edge-set recovery. This small worked board illustrates the method.

## Formal verification

Lean 4.36.0, importing only Init, checked Die946.lean. RollingStrip.Circuit encodes connectivity and degree two at every cell. RollingStrip.Rolling assigns six distinct face values per cell, constrained by quarter-turn permutations across used edges. A closed physical tour gives such consistent frames. Theorem cut_two proves two used crossings at each internal divider. Theorem outer_rule characterizes outer horizontal edges from label inequality. Theorem unique proves equality of every horizontal and vertical edge for any two such circuits with equal top-face values in both outer rows, allowing independent frames. Theorem registered excludes two different edge sets on a fully labeled three-row board of even length at least ten. The Lean model uses six distinct labels and therefore covers the fixed right-handed die used here. The worked board has its own independent Python replay.

Source SHA-256: d2f9194bee59c48b4fbd9808cf5bb861414f379d4b87c497b5b7f77a2ff97b2b
The replay printed only propext, Classical.choice and Quot.sound as axioms of registered.

## Sources and scope

Kevin Buchin, Maike Buchin, Erik D. Demaine, Martin L. Demaine, Dania El-Khechen, Sándor P. Fekete, Christian Knauer, André Schulz and Perouz Taslakian, “On Rolling Cube Puzzles,” Proceedings of the 19th Canadian Conference on Computational Geometry, 2007, pp. 141–144. The full paper’s §2.4, p. 7 and Figure 9 describe the U-turn rule. Observation 3 in the published paper, p. 144, reports enumeration for fully labeled boards with both sides at most eight. The project result combines the U-turn with the height-three crossing count to recover every edge from the two exterior rows at arbitrary length.
https://cccg.ca/proceedings/2007/05b5full.pdf#page=7
https://erikdemaine.org/papers/DiceRolling_CCCG2007/short.pdf#page=4

Dömötör Pálvölgyi, answer to Joseph O’Rourke’s “Die-rolling Hamiltonian cycles,” 2012, displays a wider rectangle with two different rollable tours. Marzio De Biasi provides another example in “Rolling a Cube Can Be Tricky,” Proposition 3.1 and Figure 4.
https://mathoverflow.net/questions/87437/die-rolling-hamiltonian-cycles
https://www.nearly42.org/vdisk/cstheory/rollingcubenpc3.pdf#page=4

All diagrams and the animation in this film are original drawings. The numbers and pip colors remain consistent throughout.
