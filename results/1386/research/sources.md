## The nine columns

The drawing uses these five-digit columns from left to right. Read each from row 0 to row 4.

    01001  00110  20000  00110  01001  00110  20000  00110  01001

Rows 4 and 0 touch in every column. Columns 1 and 9 are the separate ends of the path. The labels add to 18. The neighbor sums at the zeros are 2 at 27 dots and 3 at the other two dots, both in column 5.

## The model and the papers

Janez Žerovnik, *On 2-domination and 2-rainbow domination of cylindrical graphs* (2025). Section 3 defines the Cartesian product of a path on m vertices and a cycle on n vertices. Section 3.1 allows labels 0, 1 and 2 and requires a sum of at least 2 over the neighbors of each zero. Proposition 12 asserts γw2(Pₘ □ Cₙ) ≥ (m+2)n/3 for every m ≥ 4 and n ≥ 3. The nine columns in the film are the nine path vertices. The five positions in each column form a cycle. Substitution gives 55/3. The witness gives γw2(P₉ □ C₅) ≤ 18, and 3 × 18 = 54 < 55. [Publisher’s article, Sections 3 and 4.2](https://link.springer.com/article/10.1007/s40314-025-03201-2)

Boštjan Brešar, Michael A. Henning and Douglas F. Rall, *Rainbow domination in graphs* (2008), introduced weak 2-domination in work on rainbow domination. The test in this film uses the sum of numerical labels. [Original article](https://doi.org/10.11650/twjm/1500602498)

Hong Gao, Tingting Xu and Yuansheng Yang, *Bagging Approach for Italian Domination in Cₙ □ Pₘ* (2019). Their Theorem 7(2) supplies the upper bound 19 at n = 5, m = 9. The witness of weight 18 improves that bound here and contradicts the following report of finite sharpness for this parameter pair. The 2019 inequality itself holds here. Their upper bound of 10 for n = m = 5 already falls below the 2025 expression 35/3 at that other size. Reversing the order of the graph factors simply swaps coordinates. [IEEE article](https://doi.org/10.1109/ACCESS.2019.2931053)

Zepeng Li, Zehui Shao and Jin Xu considered weak {2}-domination on products of two cycles, including a cycle of length five. Those graphs close in both directions. The drawing in this film has open path ends. [Journal of Combinatorial Optimization](https://doi.org/10.1007/s10878-017-0157-6)

## Verification scope

The editable package includes a Lean 4.36.0 replay certificate for this particular board and an independent Python checker. The Lean certificate uses a vector with nine columns of five labels, tests all row and column indices and checks the strict inequality in integers after multiplication by three. The earlier discovery proof also treated the fixed circumference of five and path lengths m ≥ 9. Its theorem Italian1386.exact_minimum gave a minimum weight of 2m for those lengths. The finite certificate in the film suffices on its own for the displayed counterexample.

A search of articles and preprints under “weak 2-domination,” “weak {2}-domination,” and “Italian domination,” including both orders of the Cartesian factors and searches for corrections to Proposition 12, located no earlier publication of this precise nine-by-five counterexample. This limited search establishes no priority.
