# Maximum pile heights in Floridian solitaire

This exposition comes from the written explanation accompanying the research record.

The tallest pile

A four-move puzzle in Floridian solitaire

The tallest pile

Sixteen cards. On the table, two piles are tied for tallest. One of them was just made. Was that a coincidence? In a legal four-move cycle, both forced moves make a tallest pile. Let's see why. Which piles can share a table? Each pile holds a positive whole number of cards. Its height is its card count. Two piles of height three are allowed. Heights three and four together are forbidden. This is the separation rule. Every position, even halfway through a turn, must obey it.

One turn has two moves

A choice move takes one card from each of any nonempty selection of piles. Gather those cards into one new pile. Drop empty piles. The table must change. A forced move takes one from every pile. Six piles always make a new six-card pile.

Move 1    Take from every pile

Start with four piles of two and two piles of four. Six piles, sixteen cards. Take one card from every pile. The leftovers are four ones and two threes. The new pile has height six. It stands alone at the top.

Move 2    Choose three singletons

A singleton is a pile of one. Choose three of the four singletons. Their three cards make a new pile of three. One singleton and the six survive.

Move 3    Take from all five piles

Now the heights are one, three, three, three, six. Count five piles. Take from all five. The old six drops to five, and the new pile also has five. The two fives tie. Creating a largest pile allows a tie.

Move 4    Close the cycle

Choose the two fives. Each falls to four, and the two cards make another two. The starting heights are back, with a forced move due again. That is a four-move cycle.

Give the four positions names

Call the positions B, C, D and A, in that order around the loop. B and D come just before the forced moves. Let p and q count their piles. Let m be the tallest height in B. Suppose the new p-pile in C loses.

A taller rival must clear a gap

C already contains p. Separation rules out a pile of height p + 1. A taller rival must be at least p + 2. Before it lost a card, it was at least p + 3. So B must recover a pile of height m, at least p + 3, when it comes back. Where could that tall pile come from? Any original B-pile that survives gets shorter at both forced moves. A move adds one new pile. So the pile count can grow by at most one per move. The first three new piles can be at most p, p + 1 and p + 2 cards tall.

Only the last move can make m. Its ceiling is p + 3, so it must hit that ceiling. The last choice is forced to take everything That requires p + 1 piles in C, p + 2 in D, and p + 3 in A. A must give one card from every pile to make m. Also q equals p + 2. Start at D now. From D to A, A to B, and B to C, every pile gives a card. Two small heights disappear from the argument D has no singleton. Its full move adds one pile overall, so no old pile vanishes. C also gains a pile going to D. Any singleton in C would have to stay in D.

So C has no singleton. Its new p-pile tells us p is at least two. A four in D would shrink to three, two, then one in C. So D has no four either. Can two heights differ by two? Imagine D had piles of heights seven and nine. Follow the nine through three full moves. It reaches six. The last choice leaves it at six or lowers it to five. The seven is back in D. Six beside seven is illegal, so five must be there. Five and seven would be another pair two apart, lower down.

Choose the lowest such pair

Call its smaller height x. Then x and x + 2 occur in D. x cannot be one, and x cannot be two, since two would require four. So x is at least three. After three full moves and one choice, x + 2 ends at x − 1 or x − 2. x forbids its neighbor x − 1. That leaves x − 2 and x, a lower pair. Impossible. The same table must contain a pair two apart The forced move out of D makes a q-pile in A. D itself cannot contain q. If it did, the old q would shrink to q − 1 beside the new q. Those are neighbors.

A has q + 1 piles. Taking from all makes q + 1 in B, which shrinks to q in C. C also has its new p-pile, of height q − 2. Track these two piles back to D.

Both piles have to shrink

The q-pile must shrink to q − 1, because D cannot contain q. Now q − 2 cannot stay beside q − 1. It must shrink to q − 3. Since q is at least four, both survive. Their heights differ by two, which we just ruled out. The supposed taller rival is impossible. Start at the other forced move and the same proof applies. From a family of cycles to every four-move cycle Meyerowitz, Curran, Locke and Low gave the sixteen-card example and a whole family where this happens. Their paper asks whether every four-move cycle works. The proof you saw answers yes for both forced moves.

The four-move count is essential here. The authors report that the property can fail on other cycles. A full description of which four-move cycles exist as configurations remains a separate open question.

Sources and proof record

Aaron Meyerowitz, Stephen J. Curran, Stephen C. Locke and Richard M. Low. Floridian Solitaire: A New Variant of Bulgarian Solitaire, arXiv:2608.08313v1 (8 August 2026). The author's publication list identifies it as submitted.

https://arxiv.org/abs/2608.08313

https://www.richmlow.net/mathematics.html Section 4, Definition 8 gives the alternating directed graph. Section 5 distinguishes the ordinary Bulgarian-solitaire observation from Floridian cycles in general. Section 6, Example 15 gives the sixteen-card cycle, also Q(1,0,1) in the authors' three-parameter family. The proof of Proposition 1 observes the maximum-size property for both forced moves on Q(x,y,z). Section 7, Theorem 28 establishes existence for each n > 73. Section 8, fourth question, asks for the property on every four-cycle. The following question asks to characterize the four-cycles.

https://arxiv.org/html/2608.08313v1#S4 https://arxiv.org/html/2608.08313v1#S5 https://arxiv.org/html/2608.08313v1#S6 https://arxiv.org/html/2608.08313v1#S7 https://arxiv.org/html/2608.08313v1#S8 For ordinary Bulgarian solitaire, compare J. Brandt, Cycles of partitions, Proceedings of the American Mathematical Society 85 (1982), 483–486, and Theorem 2 of Meyerowitz et al. The ordinary game takes from every pile at each move. https://doi.org/10.1090/S0002-9939-1982-0656129-5

Later citation checked: V. Bandara and S. Poznanović, Bulgarian solitaire with distinguishable cells, arXiv:2611.10437v1, Section 1 and reference 21. Its conclusions concern orbit lengths when individual cards are distinguished. https://arxiv.org/html/2611.10437v1#S1 The project's contribution is the universal conclusion for every positive card total and every legal alternating four-move closed walk, including simple four-cycles. The Lean companion Floridian1063.lean represents pile multisets by lists up to permutation and proves both maximum inequalities in Floridian1063.fourMoveLargest. It imports Init only and was rechecked in Lean 4.36.0. Source SHA-256 f16756a38d0c0ad83b1eca1f59f631f0a45688a9ab928397b2b25b64bee969b5. This film gives no classification of all four-cycles or universal maximum claim for longer cycles. Literature priority is provisional.
