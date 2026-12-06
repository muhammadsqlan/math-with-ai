# Random Chomp on Ferrers boards

These mathematical notes accompany the original research record.

## The result

Both players choose uniformly among all surviving cells, including the poisoned top-left cell. A bite removes its southeast rectangle. Every finite Ferrers board with at least two nonempty rows and two nonempty columns gives the first player a win probability strictly below one half.

The worked L-shaped board has three cells. Two openings are safe, and in either case the second player next chooses between a safe cell and the poison. The first player wins with probability (2/3)(1/2) = 1/3.

## Mathematical argument

Write T for the number of actual moves, including the poison. The average of the scores +1 for even T and −1 for odd T equals 2p − 1, where p is the first player's win probability. A uniform permutation of all cells, scanned while skipping cells already deleted, realizes exactly the same game.

Condition on the unordered pair of the first two cards. If the cells are comparable, swapping the two cards changes the number of actual moves by one and leaves the same board for every fixed suffix. The paired scores cancel. If the cells are incomparable, both are played in either order, and the residual board contributes its own average score. The denominator is the number of all unordered first pairs. A singleton has score −1. By induction every residual board with the poison has nonpositive score. The neighbors immediately right of and below the poison are incomparable, and deleting their two up-sets leaves only the poison. Their contribution is −1, making the whole average strictly negative. The exact largest deficit at a fixed board size is outside the scope of this film.

Pat Devlin and Paulina Trifonova proved the two-row case in Theorems 1.3 and 1.4 and asked the general question in Conjecture 1.5, p. 75, of *Combinatorial games played randomly: Chomp and nim*, Palestine Journal of Mathematics 14(4), 2025, pp. 72–83. [Journal paper](https://pjm.ppu.edu/paper/2367-combinatorial-games-played-randomly-chomp-and-nim) · [Preprint](https://arxiv.org/abs/2401.16670)
