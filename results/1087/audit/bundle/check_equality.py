"""Check the 16 slab orientations on their exact grid in eighths."""
from collections import Counter
from itertools import permutations, product

N = 8
directions = range(4)


def slab(side, height):
    normal, high = divmod(side, 2)
    along = 1 - normal
    strip = (5, 8) if high else (0, 3)
    rest = (0, 5) if high else (3, 8)
    pieces = []
    for across, length in [(strip, (0, 8)), (rest, (0, 4)), (rest, (4, 8))]:
        bounds = [None, None, height]
        bounds[normal] = across
        bounds[along] = length
        pieces.append(tuple(bounds))
    return pieces


def inner_area(box):
    widths = [b - a for a, b in box]
    return sum(((a > 0) + (b < N)) * widths[(i + 1) % 3] * widths[(i + 2) % 3]
               for i, (a, b) in enumerate(box))


def canonical(boxes):
    layouts = []
    for axes in permutations(range(3)):
        for flip in product((False, True), repeat=3):
            def move(box):
                return tuple((N - box[j][1], N - box[j][0]) if flip[k] else box[j]
                             for k, j in enumerate(axes))
            layouts.append(tuple(sorted(move(box) for box in boxes)))
    return min(layouts)


classes = Counter()
for a, b in product(directions, repeat=2):
    pieces = slab(a, (0, 4)) + slab(b, (4, 8))
    owners = Counter(cell for box in pieces for cell in product(*(range(*r) for r in box)))
    assert len(owners) == N ** 3 and all(m == 1 for m in owners.values())
    assert all(inner_area(box) == 56 for box in pieces)
    classes[canonical(pieces)] += 1
assert sorted(classes.values()) == [4, 4, 8]
print("16 of 16 choices tile all 512 unit grid cells once, with area 56/64 for every box.")
print("Three cube-isometry classes have 4, 4, and 8 representatives in the marked slab family.")
