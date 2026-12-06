"""Finite certificate for the periodic straight-tromino packing. Python standard library."""
from collections import Counter
from fractions import Fraction

WIDTH, HEIGHT = 18, 9
# Row numbers increase down the picture. Within a row, columns are numbered from zero.
HORIZONTAL = [[5, 12], [2, 7, 14], [0], [0, 11], [1, 9], [10, 17], [10], [3, 8, 14], [5, 16]]
VERTICAL = [[11, 17], [], [5, 8, 14], [6, 15], [4, 7, 16], [], [1, 13], [2], [10]]
CHART = """006001230054123004
001230012365001235
123004004006004006
123005405001235400
012346546123006540
230050650012300651
040060060012340060
054123001230051230
365001230040060012""".splitlines()
BARS = [(x, y, direction) for direction, rows in (("H", HORIZONTAL), ("V", VERTICAL))
        for y, xs in enumerate(rows) for x in xs]

def cells(x, y, direction):
    return [((x + k * (direction == "H")) % WIDTH,
             (y + k * (direction == "V")) % HEIGHT) for k in range(3)]

def verify():
    grid = [[0] * WIDTH for _ in range(HEIGHT)]
    for x, y, direction in BARS:
        for j, (xx, yy) in enumerate(cells(x, y, direction)):
            assert grid[yy][xx] == 0, ("overlap", x, y, direction)
            grid[yy][xx] = (1 if direction == "H" else 4) + j
    assert ["".join(map(str, row)) for row in grid] == CHART
    occupied = sum(bool(t) for row in grid for t in row)
    assert [sum(len(line) for line in a) for a in (HORIZONTAL, VERTICAL)] == [18, 14]
    assert occupied == 96 == 3 * len(BARS)
    distributions = {}
    for d in ("H", "V"):
        h = Counter(sum(bool(grid[b][a]) for a, b in cells(x, y, d))
                    for y in range(HEIGHT) for x in range(WIDTH))
        distributions[d] = [h[k] for k in range(4)]
        assert sum(h.values()) == WIDTH * HEIGHT and h[0] == 0
    assert distributions == {"H": [0, 78, 42, 42], "V": [0, 76, 46, 40]}
    # Independent hole-run check on the supplied chart, including both seams.
    # A doubled cyclic line contains every possible length-three window.
    cols = ["".join(row[x] for row in CHART) for x in range(WIDTH)]
    assert all("000" not in s + s for s in [*CHART, *cols])
    assert all("00" in s + s for s in [*CHART, *cols])
    assert tuple(CHART[3][x % WIDTH] for x in (16, 17, 18)) == ("0", "0", "1")
    assert Fraction(occupied, WIDTH * HEIGHT) == Fraction(16, 27)
    assert Fraction(3, 5) - Fraction(16, 27) == Fraction(1, 135)
    return {"rows": HEIGHT, "columns": WIDTH, "bars": len(BARS), "covered": occupied,
            "all_cells": WIDTH * HEIGHT, "hit_histograms_0_through_3": distributions,
            "density": "16/27", "below_3_over_5_by": "1/135"}

if __name__ == "__main__":
    import json
    print(json.dumps(verify(), indent=2))
