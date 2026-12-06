# Arithmetic certificate behind the 56 signatures

This is the reduced system and its solution count from the earlier fixed-placement calculation. It supplies a short way to audit the classification used in the narration. No classification or placement search was rerun for the film.

Use the ordered representative probes U, incident-site function and sorted 26 pocket list in geometry.py. Sort the 156 prototype probe coordinates lexicographically. For every placed probe of every pocket whose three adjacent core sites are occupied, list the prototype indices of the copies that can contribute. Sort each row and discard duplicate rows. This produces 288 distinct equations with two terms, and 138 with three terms. For a boundary pocket the row gives an inequality (sum ≤ 1). There are 156 distinct singleton and 75 distinct two-term boundary rows.

Each two-term equality says the two bits are complements. Connect those indices with an edge. The graph has 24 bipartite components. Number them by the lexicographically least point in each component; this point is the positive root of that component. A point at even graph distance has the root bit and a point at odd distance has its complement. The root coordinates for components 1…24, in order, are

(-11,5), (-11,6), (-9,3), (-9,6), (-8,3), (-8,5),
(-6,-5), (-6,-3), (-6,9), (-6,11), (-5,-3), (-5,8),
(73,5), (73,6), (75,3), (75,6), (76,3), (76,5),
(78,-5), (78,-3), (79,-6), (79,-3), (81,-6), (81,-5).

The three-term equalities reduce to the following triples of positive root indices, each summing to one.

(1,4,12)  (1,5,9)  (1,8,12)  (1,9,11)
(2,3,12)  (2,6,9)  (2,8,12)  (2,9,11)
(3,6,10)  (3,7,12)  (3,10,11)  (4,5,10)
(4,7,12)  (4,10,11)  (5,7,9)  (5,8,10)
(6,7,9)  (6,8,10)  (7,15,17)  (8,13,18)
(9,19,24)  (10,20,22)  (11,14,16)  (12,21,23).

Every remaining two-term boundary inequality is a subpair of a displayed triple (or follows from a two-term equality already used). The exterior rows add no restrictions.

Write z[j] for root j. Subtracting triples with two matching entries gives
z[1] = z[2] = z[7] = A,
z[3] = z[4] = z[8] = B,
z[5] = z[6] = z[11] = C.

Then z[12] = 1−A−B, z[9] = 1−A−C, z[10] = 1−B−C. At most one of A,B,C is one. The final six triples specify six disjoint pairs, with sums

(z[15],z[17]) : 1−A
(z[13],z[18]) : 1−B
(z[14],z[16]) : 1−C
(z[19],z[24]) : A+C
(z[20],z[22]) : B+C
(z[21],z[23]) : A+B.

A pair of sum zero is fixed. A pair of sum one has two choices. When A=B=C=0, there are three free pairs and 2³=8 signatures. In each of the three cases with a single one there are four free pairs and 2⁴=16 signatures, totaling 48. Thus there are 56 signatures.

Components 7,8,11 each have fourteen positive and ten negative slots. Components 9,10,12 have twelve positive and ten negative slots. The other eighteen components are positive singletons. Substitution gives 69+3(A+B+C) selected slots.

The mirror half-plane forces z[16],z[17],z[18],z[22],z[23],z[24] to zero. It selects one endpoint choice for every positive-sum pair. The four possible triples (A,B,C) = (0,0,0), (1,0,0), (0,1,0), (0,0,1) therefore have terminal up-pocket masks 7,3,6,5 respectively. The 26 masks for each surviving 72-position pattern are explicitly recorded in geometry.py.

The local obstruction and exact two-tile period are in proof-and-sources.md. To check the periodic coverage directly, apply (x,y)↦(70−x−y,y) and (x,y)↦(84+x,y) to the indicated probe coordinates. Reduce the first coordinate modulo 168 and the second modulo 14. For each of the three patterns the resulting list contains 144 distinct residue pairs. Its entries are precisely the probes of the 24 pockets of a twelve-site period. This last check is a placement certificate, independent of the outlines used for drawing.
