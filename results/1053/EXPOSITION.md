# Odd-prime labelings of seven-sided prisms

This exposition comes from the written explanation accompanying the research record.

# Seven Around, Any Height

An odd-prime labeling for stacked heptagons  |  Open Math 1053 for Saqlain English transcript. Times use hours:minutes:seconds.milliseconds.

— Seven around, any height

Visual. Each level is a seven-cycle. Matching columns have a vertical edge only between adjacent levels. Start with seven dots. Join the neighbors, then close the ring from the last dot back to the first. Stack copies of the ring. Join matching dots on neighboring levels. These are the vertical edges. Can we label every dot with a different odd number so that neighbors share no factor bigger than one? — What makes a labeling work? Visual. Allowed example: gcd(21,25)=1. Forbidden hypothetical edge: gcd(9,15)=3.

With n levels there are 7n dots. Use the first 7n odd numbers, each exactly once. Each edge needs a greatest common divisor of one. We call this an odd-prime labeling. Look at 21 and 25. Both are composite, yet their only common positive divisor is one. If 9 touched 15, that edge would fail. Three divides both numbers.

— Build three levels

Visual. Level 1: 1, 3, 5, 7, 13, 11, 9. Level 2: 15, 19, 21, 25, 27, 23, 17. Level 3: 31, 37, 29, 33, 41, 39, 35. Imagine opening the rings into rows. Read each row left to right, then loop from its last entry to its first. The first row is 1, 3, 5, 7, 13, 11, 9. Its closing edge joins 9 to 1. The second row uses every odd number from 15 to 27. Find the edge from 21 to 25. The third row uses the odd numbers from 29 through 41. Trace the middle column from 7 to 25 to 33. All 21 odd labels appear once.

Vertical edges run straight down a column.

— Repeat the order, add 42

Visual. Level 4: 43, 45, 47, 49, 55, 53, 51. From level 3 to level 4 the column gaps are 12, 8, 18, 16, 14, 14, 16. Three rows use 21 odd numbers. Counting forward another 21 odd numbers adds 42. To build level four, add 42 to each entry of level one. The 1 becomes 43. The 13 becomes 55. Across the join, 31 meets 43, a difference of 12. In the last column, 35 meets 51, a difference of 16. For levels five and six, shift the second and third rows the same way. The next block adds 84.

— Why the gaps matter

Visual. Ring gaps: {2,4,6,8}. Vertical gaps: {8,12,14,16,18}. Their only odd prime factors are 3 and 7. Any number dividing both endpoints also divides their difference. Try the vertical edge from 19 to 37. Its difference is 18. The only prime factors of 18 are 2 and 3. Neither divides both labels. Across the rings, the possible gaps are 2, 4, 6, and 8. Between levels, including the join, the gaps are 8, 12, 14, 16, and 18. Every label is odd. So only two primes could cause trouble on any edge: 3 and 7.

— Where can 3 and 7 land? Visual. Columns 0–6. Multiples of 3 occur in {1,6}, {0,2,4}, {3,5}. Multiples of 7 occur in {3}, {2}, {6}. The prime masks also stay disjoint across block boundaries. Color the multiples of 3. Number the columns zero through six. The first row lights up at one and six. In the second row, zero, two, and four light up. In the third row, three and five light up. No lit dots touch around a ring. Consecutive rows share no lit column, even from the third row back to the first.

Now mark multiples of 7. They land in column three, then two, then six. Again, no two share an edge. Adding 42 preserves both patterns, because 42 is divisible by 3 and by 7. Every edge has greatest common divisor one.

— Stop at any height

Visual. For n rows the bijection uses 1,3,…,14n−1. The seven-column certificate applies to the requested heights n ≥ 3. You can stop after any full row. For four rows, you use each odd number from 1 to 55 exactly once. With n rows, the largest label is 14n − 1. The same proof covers every registered height, n ≥ 3. Seven dots per ring gave us this table and its closing edges. Changing the ring size changes what needs proving.

— What Lean verified

Visual. The formal theorem constructs a bijection Fin n × Fin 7 → Fin (7*n). Index k denotes the label 2k+1. Translation by 72 rows adds 1008 to a label. Carter and Fox asked the question for all ring sizes. They proved several sizes, including three, five, and six. For seven, Lean checked that every required label appears exactly once and that both kinds of edge have greatest common divisor one. It checked 72 row positions, then proved that shifting by 72 rows preserves the edge checks.

That last step covers every height. The three-row table is enough to build the labeling yourself. Pick a height, copy the rows, and add 42 at each repeat.

## Sources and verification

- Primary source: Holly Carter and N. Bradley Fox, Odd Prime Graph Labelings, §3. The preprint states Conjecture 13 on p. 10. The published paper states Conjecture 3.10 on p. 13.

- Preprint: https://arxiv.org/pdf/2208.08488v1#page=10

- Publisher: https://pubs.lib.umn.edu/index.php/mjum/article/view/5015

- Theorems 9–12 in the preprint cover circumferences 3, 5, 6 and powers of two at every height. Theorem 8 covers two levels at any circumference. The film explains the seven-sided case with every height n ≥ 3.

- Near comparator: Meena and Gajalakshmi, Odd Prime Labeling of Graphs Related to Circular Ladder, https://doi.org/10.26713/cma.v13i4.2173. Its circular ladder has two levels.

- Formal check: Heptagonal.oddPrime, included in Heptagonal.lean, Lean 4.36.0, import Init. It proves the label indices form a bijection and that horizontal (including wraparound) and consecutive vertical pairs have gcd one for arbitrary n. The kernel checks all 72 row positions and seven columns, then lifts the checks by translating both labels by 1008. Axiom report: propext, Quot.sound.

- This private lesson makes no historical priority claim. Voice: offline Piper en_US Lessac. Original vector artwork for this lesson.
