#!/usr/bin/env python3
"""Independent check of the minority set and its complete move neighborhood."""
from itertools import product

board = list(product(range(1, 10), range(1, 16)))
on_board = set(board)
directions = [(sign1 * a, sign2 * b)
              for (a, b) in [(2, 3), (3, 2)]
              for sign1, sign2 in product((-1, 1), repeat=2)]

def neighbors(v):
    r, c = v
    return {(r+dr, c+dc) for dr, dc in directions} & on_board

X = set(product((1, 3, 7, 9), (2, 8, 14))) | set(product((2, 8), (1, 3, 7, 9, 13, 15)))
expected = (set(product((1, 3, 7, 9), (5, 11))) | set(product((4, 6), (4, 6, 10, 12)))
            | set(product((5,), (1, 3, 5, 7, 9, 11, 13, 15))))
N = set().union(*(neighbors(x) for x in X))
minority = {v for v in board if sum(v) % 2}
assert X <= minority
assert N == expected
assert all((sum(x) + sum(y)) % 2 for x in board for y in neighbors(x))
assert (len(X), len(N), len(minority), len(board)-len(minority)) == (24, 24, 67, 68)
edges = sum(len(neighbors(x)) for x in board) // 2
assert edges == 324
print("24 minority witness squares, 24 neighbors, 67 minority board squares, 68 majority, 324 legal edges")
