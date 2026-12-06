# A bijection between two inversion-sequence avoidance classes

These mathematical notes accompany the original research record.

## The result

For every length n, reversing a specific collection of blocks gives a bijection between inversion sequences avoiding both 010 and 2012 and inversion sequences avoiding both 010 and 2102. Slots are indexed from 1. The entry in slot i is a nonnegative integer strictly less than i. A classical pattern is a subsequence whose entries have the indicated order and ties. Its indices need not be consecutive.

Starting at the first unused slot p, let x be its entry. Cut immediately after the last remaining x, then repeat at the next slot. In a 010-avoiding sequence, no interior value exceeds x: a larger value would form x, larger, x. No value in this block can occur later. For x this is the choice of the cut. For any smaller y an interior copy, the closing x and a later y would form 010. Distinct blocks therefore have disjoint sets of values.

Reverse every block in place. Any moved value v and its new position j satisfy 0 ≤ v ≤ x < p ≤ j, so the inversion bounds survive. All three patterns have equal endpoints. The endpoints of any occurrence must be in one block, which contains all its intermediate selected positions. Reversal therefore takes 2012 to 2102, takes 2102 to 2012, and preserves 010 in both directions. After reversal each block still begins and ends with x and no later block contains x. The same cuts are recovered, so a second reversal returns the input.

In the film, (0,0,0 | 3,2,1,3 | 4) maps to (0,0,0 | 3,1,2,3 | 4). The first has no 010 or 2012 and the second has no 010 or 2102. The block value sets are {0}, {1,2,3}, {4}. The moving tile with value 2 travels from slot 5 to slot 6, and hence satisfies 2 ≤ 3 < 4 ≤ 6.

## Published context

Gökhan Yıldırım, *Enumeration of inversion sequences avoiding 010 and some patterns of length four*, Hacettepe J. Math. Stat. 55(4) (2026), 1677–1687. The conclusion lists the pair (010,2012) and (010,2102); Table 1 presents finite counts. The exact enumerations in the body concern eight other four-entry patterns. https://doi.org/10.15672/hujms.1785478

Chunyan Yan and Zhicong Lin, *Inversion sequences avoiding pairs of patterns*, DMTCS 22(1) (2020), Theorem 8.2. Their bijection preserves 010 and pairs avoidance of the entire triples 201 and 210. Avoiding a four-entry extension permits triples that have no matching last entry. For instance, (0,0,0,3,1,2) contains 201 but avoids 010 and 2012. https://doi.org/10.23638/DMTCS-22-1-23 and https://arxiv.org/html/1912.03674v3#S8

Priority is provisional. This film presents the block-reversal argument and makes no worldwide priority claim.
