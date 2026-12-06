Whirling letters
Open Math 934 • reviewed ternary case

The three letters are A, B and C. A word has n ≥ 11 positions and contains at least two copies of each letter. Visit positions 1 through n, in order. At each visit, advance A to B, B to C or C to A if the old letter currently has more than two copies. At exactly two, hold. One sweep means n visits.

The period L is the first positive number of full sweeps after which the word returns. The orbit consists of the L starting words of those sweeps. Fix the other positions. The allowed value of the remaining position either cycles among all three letters or is uniquely forced. Hence each coordinate update is invertible and the finite sweep dynamics is a permutation.

The worked block starts at A B B B B C A C C C C with counts (2,4,5). The eleven outputs are A C C B B A B A A A A. The counts finish at (6,3,2). One A held, one A advanced, and two B's held. The common A-to-B advance is included in both the starting A count and the ending B count.

For the three-sweep orbit example, write ABC ABC ABC AB, then BCA BCA BCA BC, then CAB CAB CAB CA. In each group of three the successive legal A-to-B, B-to-C and C-to-A changes restore the totals, up to the cyclic renaming. Each sweep advances every tile. The three count triples are (4,4,3), (3,4,4) and (4,3,4). Each column sums to eleven and has mean eleven thirds.

For any n consecutive visits, every coordinate is visited exactly once. If the first visit is a held A, the initial A count equals two. It equals the number of held A's plus the number of A-to-B advances in this block. The final B count equals the number of held B's plus the same number of A-to-B advances. It is at least two, so the block has at least as many B holds as A holds.

Over one full orbit period let H(A), H(B), H(C) be the hold counts. Scan n complete copies of the period. Skip one visit if it does not hold A. On an A hold take a block of n visits. Stop when fewer than n visits remain. The skipped visits add no A holds. Each selected block bounds its A holds by its B holds, and the unfinished tail adds at most n−1 A holds. Thus n H(A) ≤ n H(B) + n−1. If H(A) exceeded H(B), the difference would be at least one whole hold, contradicting this inequality. Hence H(A) ≤ H(B) ≤ H(C) ≤ H(A).

The net change of the B count over a period is zero. Every A advance adds one B and every B advance removes one B, so the two advance counts agree. Repeating for C makes all three equal. Holds plus advances are the visits that read each old letter. There are nL visits in all, so each letter is read nL/3 times. Every sweep reads its starting word once. Dividing by L gives orbit-average multiplicity n/3.

Primary sources and scope
Michael Joseph, James Propp and Tom Roby, “Whirling injections, surjections, and other functions between finite sets,” DMTCS 27(3), 2025. Definitions 2.2–2.6 and Remark 2.8 give the rules. Theorem 2.10 proves equal averages for ordinary surjections and for bounded-above multiplicities. Conjecture 2.11 asks about a lower multiplicity bound, with computer verification reported for n ≤ 10. Section 2.5 and Lemma 2.20 prove the one-copy case by pairing individual holds.
https://doi.org/10.46298/dmtcs.14126
https://arxiv.org/html/1711.02411v6#S2.SS1

Matthew Plante and Tom Roby, “Rowmotion on the Chain of V's Poset and Whirling Dynamics,” Electronic Journal of Combinatorics 33(3), 2026, P3.16. Section 2.1, Theorem 8 and the paragraph that follows record the broader multiple-copy question.
https://doi.org/10.37236/14686

This lesson presents the reviewed result for three letters, minimum multiplicity two, and every n ≥ 11. Its contribution is the block-count argument above. The project checked this scope in Lean 4.36.0, theorem Whirl934.claim934. The status of other alphabet sizes and quotas requires separate review. The theorem also leaves the length of a particular orbit to be determined. Mathematical priority is provisional.
