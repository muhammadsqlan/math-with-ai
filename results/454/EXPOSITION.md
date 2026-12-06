# Preimage counts for planar Rule 172

This exposition comes from the written explanation accompanying the research record.

How many pasts? — Planar Rule 172

How many pasts? Suppose someone shows you three lights after a game. Could you work out what the board looked like one move ago? Here are two possible starting boards. Watch the light at the far right change. Both boards still give exactly this same little L. How many starting boards produce one particular L after a given number of moves?

One cell, three readings

Each square holds a bit. A bit is just a zero or a one. Pick the outlined square. Call it the center. Look directly north. If that bit is zero, the center keeps its own old bit. Follow the zero into the new square. If the north bit is one, copy the east bit, just to the right. Now the center changes from zero to one. Every square reads the old board before anyone writes a new bit. This simultaneous copying game on a flat grid is called planar Rule one seventy two.

Two ticks on a grid

Watch the bottom left square for two ticks. Its north bit is one, so it copies the one to its right. The square next to it sees a zero above and keeps its one. The third square copies a zero. The new bottom row reads one, one, zero. Higher up, the new middle row reads zero, zero and the new top reads one. All these changes happen on the same tick. On tick two, both bottom squares see zero above and keep their ones. The upper square copies the zero to its right. The final L has zero above two ones.

Running the question backwards

Now ask for a different ending. Fix zero at the north, zero at the center, and one to the east. We will keep this exact target on the right. A preimage is a starting board that actually produces this target. Here both middle switches are zero. The first two bottom bits are simply copied. Flip the bottom right bit and run the tick again. The target stays the same. Both starting pictures are preimages. There are six input squares, each with two choices. Two to the sixth power gives sixty four boards. Exactly six produce our target. We'll recover that six from the proof.

How far back must we look? Let n stand for the number of ticks. With zero ticks, the target itself has three squares. For one tick backwards, add every north and east neighbor that the rule might read. Each step backwards adds one diagonal. At two ticks the starting rows have four, three, two, and one squares. In general, the bottom row has n plus two sites. The row above has one fewer, all the way to one. Call the total number of sites M. Adding those row lengths gives M equal to n plus two times n plus three, divided by two. There are two to the M starting boards. Fair independent coin flips give every one the same chance.

Which starting bit gets copied? A cell always copies from within its original horizontal row. The choice depends on the rows above. For two ticks, label the three possible source sites A, B, and C. Let the bits above the row control its gaps. Zero favors the left side. One favors the right. The dotted guides connect bits to gaps. Which gap speaks first? Apply the same idea one row higher. Here the top bit is one, so the right gap has higher priority. That right gap contains zero. It prefers A and B over C. The remaining gap contains one, so B beats A. B is the winning site, whatever bit B happens to hold.

Read the gaps from strongest to weakest. Give a site one for a favored side, zero otherwise. The first differing digit decides. B has the highest code.

Why the winning site is the source

Start at the single top site. Build these orders downwards, one row at a time. The strongest gap between two sites decides which wins. Here is the proof that the winner really gets copied. At zero ticks, the only possible source is the cell itself. Suppose this works for t ticks. For one more tick, the old center sees the longer interval without its last site. Its east neighbor sees it without the first. By our assumption, the north bit comes from its own row's winning site. That site is exactly the strongest gap of the longer interval.

If this switch is zero, the winner is on the left side of the gap. Removing the far right site preserves it, so the old center has its bit. If the switch is one, remove the far left site instead. The eastern neighbor has the winner's bit. Those are precisely the two actions of the rule. The claim now follows for every tick.

Two smaller contests

To count winners, put fair coins on the starting triangle. Number a row's sites from zero to m. There are m gaps and m plus one sites. Write u sub m for the chance the left endpoint wins. The right endpoint has the same chance. Mirror each row and swap every zero and one. Every preferred side is now reflected. This pairs equally likely left and right wins. With no gaps there is just one site, so u sub zero is one. Pick a site called k. It wins the whole row precisely when it beats everyone to its left and everyone to its right. Look at the two shaded triangles.

The left contest uses only the shaded upper bits strictly left of k. The right uses bits at k or farther right. The shared bottom site supplies no coin to either comparison. So the two wins are independent. We can multiply their chances. Site k wins with probability u sub k times u sub m minus k. The two subscripts are the lengths of the two contests in gaps.

Finding the endpoint chance

Exactly one site wins. Add those products over every possible k, and the answer is one. For one gap, the equation is twice u sub one equals one. For two gaps, the three chances are u sub two, one quarter, and u sub two. Subtract one quarter, then divide by two. Each endpoint wins with chance three eighths. Use the letter z to keep track of length. Place our numbers before successive powers of z. Call this list of coefficients U of z. Square the series. For the z squared term we pair powers zero and two, one and one, or two and zero. Every power collects our winner probabilities, which add to one.

U squared is one plus z plus z squared, continuing forever. This geometric series is one over one minus z. Its square root with constant term one is U. By the binomial expansion, u sub m is two m choose m divided by four to the m. The choose symbol counts ways to select m items out of two m. For example, selecting two out of four gives six pairs. Six divided by sixteen is three eighths, just as we found. When do two outputs share a source? Return to the two bottom outputs after n ticks. Set m equal to n plus one. The first interval misses only the right endpoint. The second misses only the left.

An interior winner belongs to both intervals, so both outputs copy it. An endpoint winner belongs to just one. Then the two sources differ. The north output is the bit on the strongest gap. Its location was chosen using higher rows, so that bit itself is a fair coin. A left endpoint winner forces this north bit to be zero. A right endpoint winner forces it to be one. For either specified north bit, the chance of that bit together with different sources is exactly u sub m.

Turning winners into block counts

Fix the north output to zero, for example. With different sources, the two copied bottom bits are independent fair coins. Each ordered pair has chance one quarter, including zero followed by one. So a particular block with unequal bottom bits has probability u sub m divided by four. A common source can never produce two different bits. For a particular equal pair, say zero, zero, different sources still contribute u sub m over four. There is also the common source case.

Our chosen north bit with a common source has chance one half minus u sub m. That source must show zero, with chance one half. Add the contributions to get one minus u sub m, all divided by four. Multiply these probabilities by the number of starting boards. At one tick, m is two. Sixty four times three eighths divided by four is six. For a fixed equal pair, sixty four times five eighths divided by four is ten. Four targets of each kind give four times six plus four times ten. That accounts for all sixty four boards.

Where the Catalan numbers enter

The conjecture was written using Catalan numbers. The kth Catalan number is two k choose k, divided by k plus one. Starting at k equals zero, they are one, one, two, five, and fourteen. Our endpoint formula gives a convenient ratio. To get the next endpoint chance, multiply the current one by two k plus one over two k plus two. Twice the drop from one endpoint chance to the next is therefore u sub k over k plus one. Using the formula for u, that's the kth Catalan number divided by four to the k.

Call the sum from zero through n of those weighted Catalan numbers S sub n. Watch neighboring terms cancel. Only the first and last endpoint chances remain. Since the first chance is one, S sub n equals twice one minus u sub n plus one. This turns the equal and unequal probabilities into S sub n over eight, and two minus S sub n over eight.

The count, for every tick

Here is the full count. For a specified L with equal bottom bits, multiply S sub n by two to the power M minus three. For unequal bits, use two minus S sub n instead. This proves the formula for every nonnegative number of simultaneous ticks and all eight three-cell targets in this planar rule. Fair coin flips were our way of counting every starting triangle once. Henryk Fukś and Andrew Skelton stated this conjecture in section eight of their paper on two-dimensional cellular automata. Three final lights can have many pasts. Now we can count them.

Source: Henryk Fukś and Andrew Skelton, Response Curves and Preimage Sequences of Two-Dimensional Cellular Automata, section 8, Conjecture 1. https://arxiv.org/abs/1108.1559
