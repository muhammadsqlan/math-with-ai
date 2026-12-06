# Broadcast domination on a path of four-cell rings

This exposition comes from the written explanation accompanying the research record.

TWO POINTS SHORT

Audience: grades 10–12

TWO POINTS SHORT

Could 67 units of signal reach all 400 cells? There are four cells around each ring, and 100 rings from end to end. A layout costing 68 works. Can we prove that every cheaper layout fails?

ONE STEP AROUND A RING

Unroll a short cylinder. Each column on the page used to be a ring of four cells. Rows 0 and 3 still touch. From the top row, one step takes you to the bottom. You can also step left or right. At the two ends, those horizontal paths stop. WHAT CAN ONE TOWER REACH? A strength-one tower costs one. It reaches its own cell and all four neighbors. Upgrade it to strength two. It now reaches every cell at most two steps away. Two routes hit the opposite row on the ring. Count that cell just once.

Across the five touched layers the counts are 1, 3, 4, 3, 1. Twelve cells. WHY ALTERNATE THE TOWERS? Place strength-two towers three layers apart. Alternate between rows 0 and 2. Just after the first tower, its signal covers three rows. Which cell is missing? The next tower is two steps from that cell in its own row. It fills the gap. In the next layer, the towers exchange jobs. Every cell between them hears a signal.

FINISH ON A DOUBLE TOWER

Let m count the layers. q counts complete groups of six. With four layers left over, start on layer 1 and end on the very last layer. There are 2q + 2 double towers. Their cost is 4q + 4.

FINISH WITH ONE SINGLE

For a multiple of six, stop the double towers two layers before the end. Place a single tower opposite the last double tower, in the final layer. It fills the missing row in the next-to-last layer, and the three empty cells at the end. 2q double towers and one single cost 4q + 1.

PRICE THE OPEN ENDS

We need a bound that works wherever the towers stand. Give every cell three points. At each end change the outer layer to five points per cell, and the next layer to two. That is a gain of eight and a loss of four at each end. Both ends together gain eight. Four cells per layer began with 12m points. The new total is 12m + 8. HOW MANY POINTS CAN A TOWER COVER? Try a double tower in layer two. Highlight the cells it can reach. It gets three 5s, four 2s, three 3s, and one more 3. That adds up to 35.

ONE UNIT COVERS AT MOST 18 POINTS

Slide the tower in from an end. After four layers, every nearby cell has weight three. The other end is a mirror image. The table covers every possible tower position. All single-tower totals are at most 18. A double tower costs 2 and covers at most 36.

TURN REACH INTO A LOWER BOUND

Add what each tower covers. If two towers reach the same cell, its points are counted twice. When every cell hears a signal, this sum must be at least the total weight. So 18 times the budget must be at least 12m + 8.

THE 100-LAYER TEST

At 100 layers, the weight is 12 × 100 + 8, or 1,208. 67 units can cover at most 1,206 points. Two points short. The alternating layout costs 68 and covers everyone. That makes 68 the minimum.

THE SAME TWO POINTS FOR EVERY Q

For 6q + 4 layers, the required weight is 72q + 56. A budget of 4q + 3 supplies at most 72q + 54. The gap is always 2 points. The least possible cost is 4q + 4.

EIGHT POINTS FOR MULTIPLES OF SIX

For 6q layers, the required weight is 72q + 8. A budget of 4q supplies at most 72q points. It falls 8 points short. Our last single tower gives the matching cost. The minimum is 4q + 1.

WHAT THE PROOF CHECKER VERIFIED

The first Lean checks covered the nine-layer table, local tower patterns, and rounding. An independent Lean 4.19 proof then checked both exact formulas for every registered length. It checked which cells hear a tower, the layouts and their costs, and the full lower-bound count.

WHERE THE ANSWER APPLIES

This result covers four rows, strengths 1 or 2, and at least 100 layers. Only remainders 0 and 4 are in this claim. The paper already gives the other four remainders. Shorter lengths were outside this review. The little drawings explained the patterns.

CONSTRUCTIONS AND PRIOR BOUNDS

Aaron Slobodin gave the constructions in his thesis and reported checks through 99 layers. Slobodin, Gary MacGillivray, and Wendy Myrvold published the matching upper bounds and the one-unit gaps. The end weights close those gaps. The source references are in the transcript. The transcript uses mathematical symbols for the same words spoken in the narration.

# Sources and proof scope

Aaron Slobodin, *2-Limited Broadcast Domination on Grid Graphs*, University of Victoria MSc thesis (2021), §3.17. Proposition 3.17.1 constructs the upper bounds for P_m □ C_4. The text reports checks through m = 99 and poses Conjecture 3.17.1. https://dspace.library.uvic.ca/server/api/core/bitstreams/30438c0d-3d86-4fd3-9065-a8bc0d841a37/content#page=114 Aaron Slobodin, Gary MacGillivray and Wendy Myrvold, “2-limited broadcast domination on grid graphs,” Discrete Applied Mathematics 338 (2023), 158–178. Theorem 5 and §4.3 give the matching constructions. Section 6.2 develops fractional multipacking lower bounds.

https://doi.org/10.1016/j.dam.2023.05.031 https://arxiv.org/pdf/2110.08938v3#page=10 The same authors, “Proving exact values for the 2-limited broadcast domination number on grid graphs,” Discrete Mathematics & Theoretical Computer Science 25(2), article 21 (2023). Corollary 4.4, printed p. 13, gives the alternatives {4q,4q+1} and {4q+3,4q+4}. It already gives exact costs in residues 1, 2, 3, 5. Latest preprint v4 and the publisher's article agree. https://doi.org/10.46298/dmtcs.11478

https://dmtcs.episciences.org/en/articles/11478/download#page=13 https://arxiv.org/pdf/2110.08943v4#page=13 A detail when comparing the thesis and the papers. The sentence after thesis Table 3.17.1 names remainders 2 and 4. The displayed lower bound in Corollary 6.4.4 is ceil(2m/3), which gives only 4q+3 when m=6q+4. The 2023 grid-graphs paper, §6.2 after Table 16, identifies the remainders established by that bound as 2 and 5. The later exact-values paper explicitly lists two possible costs for remainder 4 in Corollary 4.4.

The registered and independently reviewed #1118 theorem concerns m >= 100 with m = 6q or 6q+4. The objective is total strength. The counting argument assigns the per-cell weights 5, 2, 3, ..., 3, 2, 5 down the path. Total weight is 12m+8. No ball of positive strength r covers more than 18r. The two cheaper integer budgets therefore fail by eight and two weight points, respectively. Original discovery check: Lean 4.19 with Std checked all 36 centers of a nine-layer cylinder, the two local coverage patterns and the symbolic rounding implications. The independent private review subsequently verified both universal optimum statements end to end in Lean 4.19, including the literal graph distances, covering layouts and their costs, and the global lower-bound count, using standard axioms. That later status is recorded in the project coordinator's Publication-shortlist.md, revision 157, entry #1118. The media build rechecks the graph counts independently in verify_math.py. The small cylinders illustrate the rule. This theorem makes no claim for m < 100, the four remaining residues, other circumferences or stronger towers. No global priority assertion is made.
