# The longest descent in a 27-chip tree

These mathematical notes accompany the original research record.

## Mathematical argument

Start 27 distinctly labeled chips at the root of the directed ordered ternary tree. At each move, choose three chips at a vertex and send them in increasing label order to its left, middle and right child. Read the final 27 occupied leaves from left to right. The maximum possible length of a strictly decreasing subsequence of that list is seven. A subsequence may skip leaves and must retain their order. In the notation of the primary paper this is D₃(3) = 7.

**A legal example.** The nine root moves use consecutive triples from (1, 2, 3) through (25, 26, 27). At each of the three children, fire the columns in the corresponding block. At each grandchild, fire its row. Each column increases downward and each row increases to the right.

| Grandchild | A, the left branch | B, the middle branch | C, the right branch |
|---|---|---|---|
| Left | 1, 4, 7 | 2, 5, 17 | 3, 9, 12 |
| Middle | 10, 13, 22 | 8, 14, 20 | 6, 15, 18 |
| Right | 16, 19, 25 | 11, 23, 26 | 21, 24, 27 |

Read each branch in row order. The leaf positions 6, 8, 12, 14, 16, 20 and 22 give the labels 22, 19, 17, 14, 11, 9 and 6. The replay in `verify_math.py` checks the legality of all 27 moves, the terminal state, the complete leaf word, the selected positions and the longest descent of this particular word.

**Why eight cannot occur.** Sort the nine labels in each branch. Call a label's position in its sorted branch its local rank. The first k labels of B came from k different root firings. Each of these firings sent a distinct chip to A below the kth label of B. Thus the kth label of A is smaller than the kth of B. The same argument compares B with C. In a later branch, a chip of the same or a higher rank therefore has a larger label. It follows that a decreasing subsequence must lose rank at every step, including when it crosses branches.

Each branch contributes at most three picks, one per increasing final triple. If a branch contributes at most one, the total is at most 1 + 3 + 3 = 7. Otherwise each branch contributes at least two. Its smallest label takes two left moves and occupies the first leaf, and its largest takes two right moves and occupies the last leaf. Neither extreme can be among two or more decreasing picks in that branch. Only ranks 2 through 8 remain. A strictly descending list of those ranks has length at most seven.

## Published context and formal check

Ryota Inagaki, Tanya Khovanova and Austin Luo, *Chip Firing on Directed k-ary Trees*, Enumerative Combinatorics and Applications 5:2 (2025), article S2R16. Proposition 8.1 on p. 12 gives the lower bound 2·3 − 1 = 5 for this case. Corollary 8.1 on p. 13 gives the upper bound 3² = 9. [Published paper, §8](https://ecajournal.haifa.ac.il/Volume2025/ECA2025_S2A16.pdf#page=12) · [DOI](https://doi.org/10.54550/ECA2025V5S2R16)

The file `ActualTernary27.lean` was replayed for this film in Lean 4.36.0, using the core library. Its theorem `ActualTernary27.exact_terminal_maximum` proves that some reachable terminal word has a decreasing subsequence of length seven and every decreasing subsequence of every reachable terminal word has length at most seven. Legal chronological firings and arbitrary interleavings are included. The file also proves the table correspondence and checks the explicit 27-move witness. The proof uses labels 0 through 26, which become 1 through 27 in the film by adding one. The final theorem's reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
