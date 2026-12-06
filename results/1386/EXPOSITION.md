# An eighteen-weight witness on a pentagonal cylinder

This exposition comes from the written explanation accompanying the research record.

# Can 18 Cover 45 Dots?

— Can 18 cover 45 dots? Here are nine rings with five dots each. Can eighteen points protect every empty dot? A published formula would require at least nineteen points. Let's test that on the drawing.

— How the cylinder joins up

Look at the first ring. Start at row zero and follow the five edges back to where you began. The purple edge joins row four to row zero. Each of the nine columns has its own return edge. Across the page, each dot joins the same row in the next column. The path stops at columns one and nine. Their dots have three neighbors. Inside, each dot has four. — What does a zero need? Give every dot a label of zero, one, or two. Its neighbors are the dots one edge away. Only a zero needs a check. Add the labels on its neighbors.

That sum must be at least two. One neighboring two can do it. So can two neighboring ones. This rule is called weak two-domination. The cost, or weight, is the sum of all the labels. We want a legal drawing with a small weight.

— A labeling you can copy

Read the five digits of each column from top to bottom. There are just three kinds of column. In A, the ones are in rows one and four. In B, the ones are in rows two and three. In C, row zero holds a two. Every other entry in that column is zero. Read across. A, B, C, B, A, B, C, B, A. Each column costs two. Nine times two is eighteen.

— Check the open ends

Start at the red ring, row zero of column one. Which of its neighbors carry points? One point comes from row one. Follow the purple return edge to row four for the other point. Now check row two at that end. Row one supplies a point. Column two supplies another in the same row. Row three works the same way, using row four and the one to its right. That covers all three end zeros. The right end is a mirror image. Here in row two, the second point comes from the left.

— Follow the points in the middle

In column three, the two at the top protects row one. It also protects row four through the return edge. Look at row two in column three. Both neighboring B columns have a one in that row. Together they give two. The same pair of B columns protects row three. The other C column, column seven, repeats this pattern. Now take a B column. Its top zero touches a two. Its zeros in rows one and four each touch two ones. The middle A has the same support the end A had, plus neighbors on its other side.

— Check every zero

Now the hollow dots show their neighbor sums. Each filled dot still shows its original label. Twenty-seven zeros receive two points. Two zeros receive three. All twenty-nine pass. Count the labels a second way. Fourteen ones and two twos give fourteen plus four, or eighteen.

— Test Proposition 12

In 2025, Janez Žerovnik stated Proposition twelve for a path of at least four vertices and a cycle of at least three. Its lower bound for the minimum weight is the path size plus two, times the cycle size, divided by three. Here the path size is nine and the cycle size is five. Eleven times five over three is eighteen and one third. An integer weight at least that large must be at least nineteen. Our legal eighteen is smaller.

— What earlier work tells us

Brešar, Henning and Rall introduced the weak two-domination rule. You may also see the name Italian domination. Gao, Xu and Yang studied this same cylinder model. Their 2019 upper bound gives nineteen here. Eighteen improves that upper bound for this board. Their five-by-five construction already gives a different size below the 2025 formula.

— What Lean checked

The Lean proof supplied here checks the allowed labels, the weight, and every zero's neighbor sum on this exact board. It also checks that three times eighteen is fifty-four, less than fifty-five. That is the comparison with the published bound. One legal board is enough to disprove a claim about every such board. Our example uses nine open columns and five dots around.

## The nine columns

The drawing uses these five-digit columns from left to right. Read each from row 0 to row 4. 01001  00110  20000  00110  01001  00110  20000  00110  01001 Rows 4 and 0 touch in every column. Columns 1 and 9 are the separate ends of the path. The labels add to 18. The neighbor sums at the zeros are 2 at 27 dots and 3 at the other two dots, both in column 5.

## The model and the papers

Janez Žerovnik, *On 2-domination and 2-rainbow domination of cylindrical graphs* (2025). Section 3 defines the Cartesian product of a path on m vertices and a cycle on n vertices. Section 3.1 allows labels 0, 1 and 2 and requires a sum of at least 2 over the neighbors of each zero. Proposition 12 asserts γw2(Pₘ □ Cₙ) ≥ (m+2)n/3 for every m ≥ 4 and n ≥ 3. The nine columns in the film are the nine path vertices. The five positions in each column form a cycle. Substitution gives 55/3. The witness gives γw2(P₉ □ C₅) ≤ 18, and 3 × 18 = 54 < 55. [Publisher’s article, Sections 3 and 4.2](https://link.springer.com/article/10.1007/s40314-025-03201-2)

Boštjan Brešar, Michael A. Henning and Douglas F. Rall, *Rainbow domination in graphs* (2008), introduced weak 2-domination in work on rainbow domination. The test in this film uses the sum of numerical labels. [Original article](https://doi.org/10.11650/twjm/1500602498) Hong Gao, Tingting Xu and Yuansheng Yang, *Bagging Approach for Italian Domination in Cₙ □ Pₘ* (2019). Their Theorem 7(2) supplies the upper bound 19 at n = 5, m = 9. The witness of weight 18 improves that bound here and contradicts the following report of finite sharpness for this parameter pair. The 2019 inequality itself holds here. Their upper bound of 10 for n = m = 5 already falls below the 2025 expression 35/3 at that other size. Reversing the order of the graph factors simply swaps coordinates. [IEEE article](https://doi.org/10.1109/ACCESS.2019.2931053)

Zepeng Li, Zehui Shao and Jin Xu considered weak {2}-domination on products of two cycles, including a cycle of length five. Those graphs close in both directions. The drawing in this film has open path ends. [Journal of Combinatorial Optimization](https://doi.org/10.1007/s10878-017-0157-6)

## Verification scope

A search of articles and preprints under “weak 2-domination,” “weak {2}-domination,” and “Italian domination,” including both orders of the Cartesian factors and searches for corrections to Proposition 12, located no earlier publication of this precise nine-by-five counterexample. This limited search establishes no priority.
