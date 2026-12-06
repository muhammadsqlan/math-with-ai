# Problem, proof and sources

For every integer n ≥ 4, the largest set of vertices at pairwise graph distance at least three in C₁₁ □ Pₙ has 2n + 1 vertices. The 11 rows form a cycle. The n columns form a path with two distinct free ends.

## Original question

Simon Brezovnik and Janez Žerovnik, *Upper Bounds for Double Roman Domination and [k]-Roman Domination of Cylindrical Graphs Cₘ □ Pₙ*, Axioms 15 (2026), article 382. The published Definition 1 specifies pairwise disjoint closed neighborhoods, equivalent to distance at least three. Lemma 1 computes 2n − floor(n/3) at circumference 9 for n ≥ 4. Theorem 8 gives a Roman domination bound with the packing number as an input. Section 6 asks for packing numbers at circumferences 11, 13 and 17. [Published paper](https://www.mdpi.com/2075-1680/15/5/382) · [DOI](https://doi.org/10.3390/axioms15050382)

The latest public preprint checked is arXiv:2604.12029v2 (24 September 2026). Definition 3, Lemma 4, Theorem 11 and §6 give the corresponding statements. [Revised preprint, §6](https://arxiv.org/html/2604.12029v2#S6)

David C. Fisher, *The 2-Packing Number of Complete Grid Graphs*, Ars Combinatoria 36 (1993), 261–270, determines the same maximum on the rectangular grid Pₘ □ Pₙ. Both coordinates of that graph are paths. Closing one coordinate adds short routes across the seam. [Journal record](https://combinatorialpress.com/ars-articles/volume-036-ars-articles/the-2-packing-number-of-complete-grid-graphs/)

Mojdeh, Peterin, Samadi and Yero, *(Open) packing number of some graph products*, Proposition 3.2, give an upper bound for a Cartesian product. Its sharpness example uses a different factor. [Proposition 3.2](https://arxiv.org/pdf/1901.06813v3#page=5)

Doğan and Toprakkaya cite Brezovnik and Žerovnik in reference 26. Their packing calculation in §6 concerns generalized Petersen graphs P(n,2). [Forward citation](https://www.mdpi.com/2073-8994/18/11/1942)

**Contribution presented here.** Open Math Chat 921 established the exact circumference-11 value for every n ≥ 4 by the upper bound and the constructions below. The public record was checked again on 5 December 2026 using the authors' names, citing papers, graph packing, 2-packing, distance codes and independence of the square of a cylindrical grid. I found no earlier statement or theorem entailing this exact result in the sources checked. Priority remains provisional.

## Proof

For rows r and s, let d = |r − s|. The shortest walk between vertices in columns i,j has length |i − j| + min(d,11 − d). Each move changes only one coordinate, and concatenating shortest walks in both coordinates reaches the lower bound. Thus a valid packing has row distance at least 3 within one column, at least 2 in adjacent columns, and no common rows two columns apart. Every pair farther apart along the path already meets the condition.

Four dots in one column would require at least 12 cyclic steps. Three dots use one of two gap patterns up to rotation. For (3,3,5) use rows 0,3,6. Only 8 and 9 survive next door, and they touch. For (3,4,4) use 0,3,7. Only 5 and 9 survive next door. If both are used, rows 4,5,6,8,9,10 are blocked in the following column by adjacency, while 0,3,7 are blocked because they repeat the first column. Only 1 and 2 remain, which touch. Thus a column with at most one dot separates successive triples. For t triples and s columns of size at most one, t ≤ s+1, including t=0. Comparing each column against size two gives total ≤ 2n+t−s ≤ 2n+1.

For the four-column example use A=(0,3,7), B=(5,9), C=(2), D=(4,7,10). The within-column cyclic distances are at least 3. The minimum row separations on adjacent pairs are respectively 2,3,2. A and C are disjoint, as are B and D. Other pairs are already at least three columns apart. This gives nine dots.

For j ≥ 0 use the triple Tⱼ=(4−j,7−j,10−j) and singleton Uⱼ=(1−j), with row labels read modulo 11. Start at T₀. A repeat appends Uⱼ,Tⱼ₊₁ after Tⱼ. Adjacent row distances from Uⱼ to its left and right triple are (3,5,2) and (2,5,3). Triples one shift apart are disjoint, as are consecutive singleton rows. Translating by −1 preserves all distances. After k repeats the length is 1+2k and weight 3+4k = 2(1+2k)+1. This gives all odd n ≥ 5.

For even n start at the four-column example, whose last column is T₀, and use the identical repeats. The additional distance-two condition at the join is that C=(2) and U₀=(1) are disjoint. After k repeats the length is 4+2k and the weight 9+4k = 2(4+2k)+1. Together the constructions meet the upper bound for every n in scope.

## What Lean checked

The supplied, unchanged Cylinder11.lean imports only Init. In Lean 4.36.0, Cylinder11.maximum_packing quantifies over arbitrary lists of n eleven-bit columns, with n ≥ 4. Its conclusions are the bound for every list satisfying the three local mask tests and the existence of a valid list attaining the bound. The kernel checks finite local lemmas, induction for the bound and periodic attaining constructions. The equivalence of this mask predicate with graph distance is the elementary product-distance proof above. The program does not instantiate a separate graph library. The reported foundational axioms are propext, Classical.choice and Quot.sound. The replay exited successfully before media production.

Changing 11 changes the gap classification, the masks and the constructions. At circumference 12 a column can already contain four points at rows 0,3,6,9. No value for 13, 17 or another circumference is asserted.
