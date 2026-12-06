"""Recheck the two lesson examples by enumerating exact cube-vertex blueprints."""
from itertools import permutations

AXES = (1, 2, 4)

def classify(rows):
    cells = sorted(((x, y) for y, length in enumerate(rows)
                    for x in range(length)), key=lambda p:(sum(p), p))
    start = {(0,0):0, (1,0):1, (0,1):2, (1,1):3}
    totals = [0, 0]
    def visit(index, corners, faces):
        if index == len(cells):
            totals[0] += 1
            totals[1] += int(len(faces) == 6)
            return
        x, y = cells[index]
        positions = ((x,y), (x+1,y), (x,y+1), (x+1,y+1))
        p = corners[x,y]
        for u, v in permutations(AXES, 2):
            chart = dict(zip(positions, (p,p^u,p^v,p^u^v)))
            if any(pos in corners and corners[pos] != bit for pos,bit in chart.items()):
                continue
            normal = 7 ^ u ^ v
            visit(index+1, corners | chart, faces | {(normal,p & normal)})
    visit(1, start, {(4,0)})
    return tuple(totals)

if __name__ == "__main__":
    for rows in [(4,1,1,1), (4,2,1,1)]:
        print(rows, classify(rows))
    assert classify((4,1,1,1))[1] > 0
    assert classify((4,2,1,1))[1] == 0
