"""Independent finite verification, Python 3.10+ standard library only."""
from functools import lru_cache

K = 48
lengths = (4, 4, K)
adj = [0] * (1 + sum(lengths))
arms = []
cursor = 1
for length in lengths:
    ray = list(range(cursor, cursor + length))
    for u, v in zip([0] + ray, ray):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    arms.append(ray)
    cursor += length

def points(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit

def neighbours(mask):
    result = 0
    for v in points(mask):
        result |= adj[v]
    return result

# Adjoin one neighbour at a time. Every connected set admits such an order.
levels = {1 << v for v in range(len(adj))}
blocks = set()
for size in range(1, 6):
    if size in (1, 4, 5):
        blocks.update(levels)
    if size < 5:
        levels = {s | (1 << v) for s in levels for v in points(neighbours(s) & ~s)}

@lru_cache(maxsize=65536)
def connected(mask):
    frontier = mask & -mask
    seen = frontier
    while frontier:
        frontier = neighbours(frontier) & mask & ~seen
        seen |= frontier
    return seen == mask

@lru_cache(maxsize=None)
def grundy(mask):
    values = set()
    for deleted in blocks:
        if mask & deleted == deleted:
            kept = mask ^ deleted
            if connected(kept):
                values.add(grundy(kept))
    return next(v for v in range(len(values) + 1) if v not in values)

def segment(ray, n):
    return sum(1 << v for v in ray[:n])

path = ''.join(str(grundy(segment(arms[2], k))) for k in range(K + 1))
words = {(2, 2): "32101032", (4, 4): "1012023013123204"}
def expected(a, b, k):
    if (a, b) in words:
        w = words[a, b]
        return int(w[k % len(w)])
    return int("01012323"[(1 + a + b + k) % 8])

assert all(int(v) == int("01012323"[k % 8]) for k, v in enumerate(path))
for a in range(5):
    for b in range(5):
        for k in range(K + 1):
            s = 1 | segment(arms[0], a) | segment(arms[1], b) | segment(arms[2], k)
            assert grundy(s) == expected(a, b, k), (a, b, k, grundy(s))
star = ''.join(str(grundy(1 | segment(arms[0], 4) | segment(arms[1], 4)
                          | segment(arms[2], k))) for k in range(K + 1))
print("paths =", len(path), "stars =", 25*(K+1), "connected deletion blocks =", len(blocks))
print("first path cycle =", path[:8], "first star cycle =", star[:16])
print("states evaluated =", grundy.cache_info().currsize)
