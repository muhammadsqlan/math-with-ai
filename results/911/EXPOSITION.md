# A 187-coin plan for nine mints

This exposition comes from the written explanation accompanying the research record.

# Nine Mints, Two Weighings

Two weighings. Nine mints. Nine mints send you coins. A mint is a place that makes money. Each mint makes either all genuine coins or all fakes. Any group of the nine could be guilty. You know what one genuine coin weighs. All fakes weigh the same, but you don’t know whether they’re heavier or lighter. You get two exact scale readings. Can you name every guilty mint if both loads must be chosen in advance? What goes on the scale? Here’s the plan. Each numbered column belongs to one mint.

Read down a column to see how its coins are used. The top row gives the first load. For example, put eight coins from mint two on the scale. The next row gives the second load. This time, just one coin from mint two goes on. Across all nine mints, the first load contains 128 coins. The second contains 133.

Borrow once, weigh twice

How many different coins do we need to borrow? Zoom in on mint eight. Borrow 38 coins. Put 35 on the scale the first time, keeping three aside. Then weigh those same 35 together with the other three. All 38 go on the second time. So borrow the larger count in each column. Add the nine larger counts and you get 187 coins.

Two readings come in

Let’s run a case without telling you which mints are guilty. Suppose one genuine coin weighs five grams. If every coin were genuine, the first load would weigh 128 times five, or 640 grams. The second would weigh 133 times five, or 665 grams. Now the scale reads 692 grams and 679 grams. Subtract each expected weight from its reading. That leaves 52 extra grams in the first load and 14 in the second. Where did those extra grams come from? Which mints fit? We’ll write two counts as an ordered pair.

The first number always belongs to the first weighing. Try mints two and five. Add their columns. Eight plus eighteen gives 26 fake coins in the first load. One plus six gives seven in the second. That makes the ordered pair (26, 7). Divide the 52 extra grams by 26 coins. Then divide 14 by seven. Both give two extra grams per fake. That makes mints two and five a possible answer. How do we know another group couldn’t explain the same readings?

Follow the line

Plot the first weight difference horizontally and the second vertically. Start where both differences are zero. If each fake added one gram, our two mints would give the point (26, 7). Double the extra weight and both coordinates double. The observed point, (52, 14), sits on the same straight line through zero. If each fake were one gram lighter, the point would land on the opposite side of zero, still on that line. Each possible group has a count pair. Its unknown weight change can move the reading along one line.

It cannot change which line.

One point for every group

To test every group, start with no guilty mints. Record zero coins in each weighing. At each mint, keep every pair already on the list. Also make a copy with that mint’s two counts added. There are two choices for each of nine mints. Two to the ninth power means nine factors of two. That gives 512 groups. Take out the empty group. Only it can give zero twice, because every mint contributes to at least one weighing. That leaves 511 nonempty groups. A picture can hide very close lines.

We need an exact test. Can two groups share a line? Take our pair, 26 and seven. Another guess, mints two and six, gives 28 and eleven. The slope of a line is its rise divided by its run. These slopes are seven over 26 and eleven over 28. If the slopes were equal, multiplying both fractions by 26 times 28 would give equal cross products. Here, 26 times eleven is 286, and seven times 28 is 196. The products differ, so the lines differ. What about a vertical line? Mint nine gives zero, fifty-six.

One cross product is zero. The other is 56 times the first count of the other group. To match, that first count must also be zero. Now compare each of the 511 pairs with every other pair, counting each comparison once. That makes 130,305 comparisons. The smallest gap between cross products is one. None are equal. Every nonempty group has its own line. So the line through our readings identifies one group. Mints two and five are the answer. How many coins are enough? In 2014, David Reynolds gave a nine-mint plan using 193 coins.

Tanya Khovanova described how to test such plans. This plan needs just 187 coins. That saves six coins and still handles every group in two preplanned weighings. Could a different plan use 186 coins, or fewer? The minimum for nine mints is still unknown.

## Weighing card

| Mint | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Total |

|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|

| First | 4 | 8 | 8 | 14 | 18 | 20 | 21 | 35 | 0 | 128 |

| Second | 0 | 1 | 2 | 1 | 6 | 10 | 19 | 38 | 56 | 133 |

| Borrow | 4 | 8 | 8 | 14 | 18 | 20 | 21 | 38 | 56 | 187 |

## Sources and scope

- David Reynolds. Nine-mint, 193-coin construction. Comment 13, June 29, 2014, on Tanya Khovanova’s “ApSimon’s Mints.” https://blog.tanyakhovanova.com/2014/06/apsimons-mints/

- Tanya Khovanova. Attacking ApSimon’s Mints (2014), Theorem 1 and the preceding treatment of the empty subset. https://arxiv.org/html/1406.3012v1

- Tanya Khovanova. ApSimon’s Mints Investigation (December 2014), final paragraph. https://blog.tanyakhovanova.com/2014/12/apsimons-mints-investigation/

- David Applegate’s seven-mint designs in OEIS A007673 supplied six starting columns after a change of coordinates. https://oeis.org/A007673

- Richard J. Mathar. ApSimon’s Mint Problem with Three or More Weighings (2014), Table 2. https://arxiv.org/html/1407.3613v1

The fixed plan proves that 187 coins suffice. Optimality remains open. The editable source includes the direct exact-integer check and the Lean certificate.
