# A binary counterexample to a multiplicity bound

This exposition comes from the written explanation accompanying the research record.

A binary word that breaks the predicted cap A binary word is a row of zeros and ones. This one is 256 bits long. There's a claim about how many counting tests a single word can pass. The prediction for this word was five levels. We'll see it pass six, starting with a four-bit example.

One window, four starts

Lay out zero, one, one, zero in a circle. A window picks out the next two bits, including the bit where you start. Start at the first zero. You read zero one. Move one place and you read one one. Start at the third bit and you get one zero. At the fourth, wrap back to the beginning and you get zero zero. Those are all four possible pairs, each appearing once. Windows can overlap because every position gets a turn. The window length is called the order. The number of times each pattern must occur is called the multiplicity.

Here the order is two, and the multiplicity is one.

One cut changes the test

Nesting adds a rule. Keep the written starting point fixed and split the word into equal halves. Our halves read zero one and one zero. In each half, the smaller, one-bit window finds one zero and one one. Now write the very same circle starting one place earlier. The whole circle still has all four pairs. But the cut now gives two zeros on the left and two ones on the right. Each half is missing a bit. That's why we need the actual cut points. At each level, every block is a separate little circle.

The proposed ceiling

In his 2020 thesis, Franco Frizzo proposed a ceiling for nested binary words like these. It says the order can go no higher than the multiplicity plus one. If every pattern must occur four times, the proposed ceiling is four plus one, or five. To break that claim, one word must reach order six and pass every smaller test with the same multiplicity of four.

The 256-bit witness

Here is the entire word. Read across each row from left to right, then move down. The line breaks just save space. The first eight rows give the first half. To make the second half, read the first half backward and flip every bit. For example, the last five bits of the first half are zero, one, one, zero, zero. Reverse them, then swap zeros and ones. You get one, one, zero, zero, one, the beginning of the second half. That recipe specifies the word. To see why it works, we still have to count.

What has to be checked

For a six-bit window, each of the six positions has two choices. That gives 64 possible patterns. Four starts for each pattern requires 256 starts. The whole word has that many positions. Now halve the word. Each half gets a five-bit window and must have four of every five-bit pattern. Halve again for four-bit windows, and keep going. At the bottom, each eight-bit block needs four zeros and four ones. Every window wraps inside its own block. Let's check one of the sixteen-bit blocks by hand.

Sixteen starts by hand

These are the first sixteen bits. The four boxes count zero zero, zero one, one zero, and one one. At start one, we see one one. Start two gives one zero. Start three gives zero one. Starts four and five add one one and one zero. The next four starts all give zero zero. From start ten through start fifteen, watch each pair add a mark to its own box. There is one start left. The last bit is one. Wrap to the first bit of this block, also one. That last one one brings every box to four.

Halving this block gives two eight-bit children, each with four zeros and four ones.

Across the whole word

The same check works with six-bit windows. Number the positions from one to 256. Look at the pattern made of six zeros. A run of seven zeros gives two overlapping starts. One run gives starts 94 and 95. Another gives 221 and 222. Those are all four. Now count every pattern. Each box stands for a different string of six bits, in binary counting order. As the window travels around the word, add one to the matching box. After 256 starts, all 64 boxes show four.

All six levels

Here are the exact counts. Each row uses a different window length. The middle columns count blocks and possible patterns per block. For each block, start one counter at zero for every possible pattern. Slide the window one place at a time, wrapping at that block's end. The last two columns give the smallest and largest final counter at that level. Both are four in every row. That covers 63 blocks and 384 block-and-pattern counts. The editable source includes the word and a short checker.

What the word settles

The proposed ceiling says five. This word reaches six at multiplicity four. One counterexample disproves the ceiling. Can a word reach order seven with every pattern appearing four times? That remains open. The definition and the proposed bound come from Franco Frizzo's thesis. The result here is the explicit word and its six verified levels.

Primary source

Franco Frizzo, Secuencias maravillosas anidadas. Universidad de Buenos Aires, 2020. Definition 4, printed p. 10. Conjecture 1 in Chapter 4, printed p. 16. https://dc.sigedep.exactas.uba.ar/media/academic/grade/thesis/tesis_yXEsXlX.pdf#page=21

Related terminology

Roswitha Hofer and Gerhard Larcher, Discrepancy bounds for normal numbers generated by necklaces in arbitrary base. Journal of Complexity 78 (2023), 101767. Definition 1. https://doi.org/10.1016/j.jco.2023.101767 Exact witness in hexadecimal, most significant bit first

d8353a47f095b85c

8bd88de80fa959cc

cc656a0fe84ee42e

c5e256f01da353e4
