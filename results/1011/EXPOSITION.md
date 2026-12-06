# Universal words with three windows omitted

This exposition comes from the written explanation accompanying the research record.

The three missing windows

A bit is a zero or a one. Slide a five-bit frame along this ribbon. Move just one place. Four bits stay inside the frame, but the five-bit word changes. There are thirty-two five-bit words. Which three could we skip and still read every other word exactly once?

One ribbon that works

Cross off 00000, 11111 and 01100. Here is a ribbon that skips exactly those three. Watch the frame move and the board fill. Each tile lights up once when its five bits appear. Thirty-three bits give twenty-nine windows. We count the three missing words once, no matter how many ribbons work.

One word, one arrow

Let n be the window width. Write M for two to the power n, the number of binary words of that width. Make a station for each string of n minus one bits. Each n-bit word goes from its first station to its last. For example, 11000 goes from 1100 to 1000. The next window starts at 1000. Start with the first station and append the last bit of each arrow. That spells the ribbon, one arrow per window. When can one trip use every arrow? At every station there are two ways in and two ways out.

Either bit can be added at either end. During a trip, arrivals match departures, except for one extra departure at the start and one extra arrival at the finish. A round trip balances everywhere. All surviving arrows must belong to one piece when we ignore direction. These two tests guarantee an Euler trail, a trip using every arrow exactly once. Here is why. Join the finish back to the start temporarily. Follow unused arrows into loops and splice them together wherever they meet.

Then remove the temporary arrow.

The shortest round trips

A loop takes you back to the same station in one step. Only the all-zero and all-one words do this. A two-step round trip on two different stations must alternate zeros and ones. That gives just one pair of opposite arrows. For a triangle, repeat three bits. Every nonconstant three-bit block is a rotation of 001 or 011, so there are two triangles. Count the deletions that include a loop Deleting an arrow reverses the degree imbalance left in the graph. So we can apply the same balance test to just the three deleted arrows.

With both loops deleted, any ordinary arrow can be third. That gives M minus two choices. With exactly one loop deleted, the other two arrows must meet head to tail. Otherwise two spare departures could not be matched. Each ordinary station has four ways to pass through. Each constant station has just one after loops are removed. There are M over two stations in all. This gives two M minus six ordered passes. The opposite pair occurs in both orders, so subtract one. Either loop can be chosen.

Count the deletions with no loop

If the opposite pair is deleted, it already balances. Any third arrow except that pair and the two loops works. This gives M minus four. Now exclude both loops and the opposite pair. The three deletions must form one three-step trail. Why one trail? Only one piece can carry unmatched endpoints. A separate balanced piece would need a cycle of at least three arrows, using every deletion.

Count a walk from its middle

Pick a middle arrow from the M minus two ordinary arrows. There are usually two ways in and two ways out, making four walks. Four middle arrows touch a constant station. Two enter one and two leave one. Each loses two extensions because its loop is unavailable. That leaves four times M minus two, less eight, or four M minus sixteen three-step walks before correcting for repeats. Different starts can name the same set Four walks reverse direction on the first two steps. Choose either start on the opposite pair, then either exit.

Four more reverse on the last two. Two walks reverse twice and appear in both lists. Throw out four plus four minus two, which is six walks. Each of the two triangles appears from three starts but is one deletion set. Subtract two extra starts per triangle. Every remaining open path has just one order. The fourth case gives four M minus twenty-six. Adding all four cases gives ten M minus forty-six triples that pass the balance test. A balanced triple can strand a window Take five-bit words again.

Cut the two connectors at the all-zero station and delete the all-ones loop. The deleted connectors form a path, so the balance test passes. But the zero loop is stranded. You cannot read it in the same trip as any other arrow. Why every small cut looks like this Split the stations into two colors. To separate the colors you must delete every arrow that crosses between them. Shorten the labels by one more bit. Each old station is now an arrow. At a shorter label, two arrows enter and two leave.

Each pairing represents one old arrow. Let i count the teal arrows entering, and o the teal arrows leaving. Multiply the choices for teal in and gold out, then add the choices for gold in and teal out. The table gives only zero, two, or four crossings. A genuine split needs some crossings, so with three deletions just one junction can mix colors. Every teal arrow enters once and leaves once. Everywhere else, the local counts match. So the mixed junction must have one teal entrance and one teal exit.

The other color has nowhere to go

The shorter labels lie on a cycle that visits each one once. To see why, go one level shorter again. Its arrows are exactly these labels. You can get to any station by appending its bits, and the degrees balance. An Euler tour uses every arrow once, giving the cycle we need. Drop the mixed junction from that cycle. The remaining junctions still form one path. Since none mixes colors, they all have the same color. The other color has only one arrow left, entering and leaving the mixed junction itself.

That loop represents an all-zero or all-one station in the original graph. Five failures at each constant station The two deleted connectors leave a spare departure at the left endpoint and a spare arrival at the right. Keep the stranded loop. The third deletion may be the other loop, either arrow entering the left endpoint, or either arrow leaving the right. Each choice keeps at most one spare pair. For every width at least five, no arrow goes from the right endpoint straight to the left.

The required overlapping bits start differently. So the list has five different choices. Swap zero and one for five more. No triple can cut all four connectors, so the two lists are disjoint. Exactly ten triples fail. How many triples work? From ten M minus forty-six balanced triples, subtract ten disconnected ones. Replace M by two to the power n. This proves the formula for every n at least five. For five bits, ten times thirty-two minus fifty-six gives two hundred sixty-four.

There are four thousand nine hundred sixty ways to choose any three of the thirty-two words. That is about a five percent chance. The ribbon from the start is one example of the two hundred sixty-four successful omission sets.

The problem and what this settles

Chen, Kitaev, and Sun asked for the probability that a linear universal word survives random omissions. Their Theorem Five gives a lower bound here. Theorem Eight gives an exact answer for two omissions. Xu and Lu studied restricted edge connectivity in these graphs. Our reviewed contribution counts the triples that pass both the balance and connectivity tests. This settles three omissions for binary words of width at least five. The broader question is a comparable exact formula for an arbitrary number of omissions.

Primary problem and comparison

Herman Z. Q. Chen, Sergey Kitaev and Brian Y. Sun, “Lower Bounds, and Exact Enumeration in Particular Cases, for the Probability of Existence of a Universal Cycle or a Universal Word for a Set of Words,” Mathematics 8 (2020), article 778. Section 1 asks for P_w(n,k,s), the probability that the retained words admit a linear universal word. Theorem 5, equation (6), gives a lower bound for k = 2 and n ≥ 5. Theorem 8 gives the exact linear-word probability when s = 2. Table 3 includes P_w(4,2,3) = 13/70.

https://doi.org/10.3390/math8050778

https://arxiv.org/abs/1908.01116

Jun-Ming Xu and Min Lu, “Restricted Edge-Connectivity of de Bruijn Digraphs,” Ars Combinatoria 87 (2008), 385–392. This study establishes a connectivity invariant for de Bruijn digraphs. The counting argument in this lesson includes its own proof of the cut description it uses. https://combinatorialpress.com/ars-articles/volume-087-ars-articles/restricted-edge-connectivity-of-de-bruijn-digraphs/ Shuo Tan and Jeffrey Shallit, “Sets Represented as the Length-n Factors of a Word,” Corollary 19, preprint (2013). Their exact enumeration for host lengths t with n ≤ t < 2n concerns a different length range. The host here has length 2^n + n − 4.

https://arxiv.org/pdf/1304.3666#page=11

Scope of this lesson

The reviewed contribution for Open Math #1011 is the closed count 10·2^n − 56 for unordered triples of distinct omitted binary words, for every n ≥ 5 in a linear host. The literature check located the lower bound and the exact two-omission result above. Priority is provisional. The lesson leaves the problem of comparable general formulas for an arbitrary number of omissions open.

Worked example

With width five, omit 00000, 01100 and 11111. A 33-bit witness is 110000100011010010101110011110110. Its 29 consecutive five-bit windows are pairwise distinct. The three omitted words form a single unordered set. Of the 4,960 possible triples, 264 admit a witness, a probability of 33/620.
