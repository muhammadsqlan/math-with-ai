# Sources and proof scope

Aaron Slobodin, *2-Limited Broadcast Domination on Grid Graphs*, University of Victoria MSc thesis (2021), §3.17. Proposition 3.17.1 constructs the upper bounds for P_m □ C_4. The text reports checks through m = 99 and poses Conjecture 3.17.1.
https://dspace.library.uvic.ca/server/api/core/bitstreams/30438c0d-3d86-4fd3-9065-a8bc0d841a37/content#page=114

Aaron Slobodin, Gary MacGillivray and Wendy Myrvold, “2-limited broadcast domination on grid graphs,” Discrete Applied Mathematics 338 (2023), 158–178. Theorem 5 and §4.3 give the matching constructions. Section 6.2 develops fractional multipacking lower bounds.
https://doi.org/10.1016/j.dam.2023.05.031
https://arxiv.org/pdf/2110.08938v3#page=10

The same authors, “Proving exact values for the 2-limited broadcast domination number on grid graphs,” Discrete Mathematics & Theoretical Computer Science 25(2), article 21 (2023). Corollary 4.4, printed p. 13, gives the alternatives {4q,4q+1} and {4q+3,4q+4}. It already gives exact costs in residues 1, 2, 3, 5. Latest preprint v4 and the publisher's article agree.
https://doi.org/10.46298/dmtcs.11478
https://dmtcs.episciences.org/en/articles/11478/download#page=13
https://arxiv.org/pdf/2110.08943v4#page=13

A detail when comparing the thesis and the papers. The sentence after thesis Table 3.17.1 names remainders 2 and 4. The displayed lower bound in Corollary 6.4.4 is ceil(2m/3), which gives only 4q+3 when m=6q+4. The 2023 grid-graphs paper, §6.2 after Table 16, identifies the remainders established by that bound as 2 and 5. The later exact-values paper explicitly lists two possible costs for remainder 4 in Corollary 4.4.

The registered and independently reviewed #1118 theorem concerns m >= 100 with m = 6q or 6q+4. The objective is total strength. The counting argument assigns the per-cell weights 5, 2, 3, ..., 3, 2, 5 down the path. Total weight is 12m+8. No ball of positive strength r covers more than 18r. The two cheaper integer budgets therefore fail by eight and two weight points, respectively.

Original discovery check: Lean 4.19 with Std checked all 36 centers of a nine-layer cylinder, the two local coverage patterns and the symbolic rounding implications. The independent private review subsequently verified both universal optimum statements end to end in Lean 4.19, including the literal graph distances, covering layouts and their costs, and the global lower-bound count, using standard axioms. That later status is recorded in the project coordinator's Publication-shortlist.md, revision 157, entry #1118. The media build rechecks the graph counts independently in verify_math.py. The small cylinders illustrate the rule. This theorem makes no claim for m < 100, the four remaining residues, other circumferences or stronger towers. No global priority assertion is made.
