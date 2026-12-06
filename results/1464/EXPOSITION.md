# A sparse maximal packing of straight trominoes

These mathematical notes accompany the original research record.

## The claim

A maximal packing of the infinite square grid by straight three-cell bars can have covered density 16/27, which is below the proposed minimum of 3/5. The exact least density remains open.

## Checking the mathematics

Run `python -B source/proof.py` from the directory containing `source`. This requires only Python 3 and its standard library.

The basic rectangle has 18 columns and 9 rows. Repeat both the bars and the rectangle in both directions. A bar is specified by its leftmost cell for a horizontal bar or its top cell for a vertical bar. The coordinate lists use columns 0 through 17 and rows 0 through 8, counted from the upper left. The checker reads every bar start, places all three cells modulo the two periods, and rejects shared cells. It compares the result with the separately provided nine-line chart. The chart uses 0 for empty, 1–2–3 for a horizontal bar from left to right, and 4–5–6 for a vertical bar from top to bottom. This also accounts for bars extending through a repeat edge. The periods are longer than each piece, so the disjoint bars on the repeated rectangle give disjoint translates on the plane.

Maximality can be checked by hand on the chart. Read each row cyclically, then each column cyclically. None has three consecutive zeros. In every row and column, the longest circular run of zeros has length two. For example, the fourth row ends in two zeros and starts with a 1. A rightward trial beginning in the next-to-last column has to use that occupied first cell of the neighboring copy.

The program also tests every one of the 162 start positions in each orientation. Counts of trials encountering zero, one, two and three occupied cells are 0, 78, 42, 42 across and 0, 76, 46, 40 down. Every new piece in the infinite plane is a translate of one of these trials, so none can be added.

The rectangle contains 18 horizontal starts and 14 vertical starts. These 32 bars represent 96 distinct occupied cell positions among 162 positions, giving 16/27. In a large viewing square, all complete repeat rectangles have this ratio. The cells outside those complete rectangles lie within a fixed distance of the square's boundary, so their fraction tends to zero as the side length grows. Finally 16/27 equals 80/135, while 3/5 equals 81/135. The difference is 1/135.

The opening five-cell strip is a teaching example. The infinite comparison example repeats a horizontal bar and two holes in each row and shifts the row one cell right on each step down. Its rows and columns cycle through groups with three occupied and two empty cells. The proposed 3/5 fraction is credited to Wayne Goddard's conjecture.

## Prior work

Wayne Goddard, “Mistilings with dominoes,” *Discrete Mathematics* 137 (1995), 361–365, Section 4, Conjecture 1. The paper explicitly gives 3/5 as the proposed value for a straight three-cell bar. [Publisher record](https://www.sciencedirect.com/science/article/pii/0012365X93E0149X) · [Author's paper](https://people.computing.clemson.edu/~goddard/papers/dominoMistiling.pdf)

Emma Miller, Mitchel O'Connor and Nathan Shank, “Clumsy Packing of Polyominoes in Finite Space,” *The PUMP Journal of Undergraduate Research* 7 (2024), 51–68, Section 3.1, discusses the infinite-board conjecture while studying finite-board packings. [Journal article](https://doi.org/10.46787/pump.v7i0.3638)
