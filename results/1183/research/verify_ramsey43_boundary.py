"""Exact private certificates for extensions of two induced subgraphs of r55_42some.g6.

Python 3.8+ and standard library. Run normally, without -O.
The literal donor is row 0 at https://users.cecs.anu.edu.au/~bdm/data/r55_42some.g6 .
Indices in the donor, local cores, and masks are zero based. A one bit is red.
"""
import base64
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from zlib import decompress

DONOR = "i?Udjp^j}?W@`bIRhHgk\\SY~ECeQS\\CniuKP]RQLdsX~F?b|L?h_SvygSNziSVdZ`P|CxamFHKax[PhPyVEYxAqkY\\_xCfYxNscNtb]k_uFsLruaJwr`nPMMc]\\qGhwyhfLjTELQ}T]h@qtuW"
CORE = (0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 25, 27, 33, 34, 38, 40)
COLORS = "eNqNVYkCgyAIVbI5M63//9pxaB5p6xmFQKQE4pxzH4ZJ+AwAIDSWfr/mJULoJdvWUoYPPshXei3JUId6Ngif+ys3k7hngBDwwnupNWbfCyUOhOSVJ4uotQaAGKMjAF6QwoQ30smT7NCfWLIXR/6HtlY+mx7lC3PPT/o++jGeiHgSj89oTpLQ0wMNuv7907eW+d/n53nme+HalcVTVlVo5nuWRXVqjGxFR3kyekM0myA/hRNHmaGReHorz5l/Dwmk78Movip0SlPL8kbrJWBOaE5Ip6kaNGef2c0u9yzrq3rRSy/S+m2pL4xasqaxraahzwTzw4iwd8A6VLsyFbMzUyx4/0Y5ZYwCHMh4KgmtFa9VZ9IKUUolRkU1gi5jlDQfJ7tXQBfr2OFakIOx5lJYU0jKdBaemZygU1aGTed44zz9ed4kDr3+Ab6/0lW4HusXR7Hb7jY6hYVjwDuuv7BcdyTe7yYfLPx2ZezW8PirJXU/bxDt1yKh24MO1QEkcG6ctDdxaCcyZnN/tH20SY6ks+kcZ7KQZvibUIM6AL7nk1uWXJ/f/A6NzrLpGOSVfY98/vNCnaNJbkjRBFDKWjyE8UjOhKXEsjrCMvOQ575252ahH+v8U1dpFI/NhFpzxHWe7dpFVv/r8NS+Or0/3pyD/nBjeBz3OXUbE7y/dHWRTR35mzcUJ9Q821U8F8RmTqxA/O55EnF/Tu2NV4JM0JYHXpzE+JSTebk6ROGuGjyaCnwsvFuo28pqW0It4bN6gCJ3RkiwXFCWz3tl2yE6USUcCGAo7B2GCRTvj0QZFi3V2QwUHvz/j5wFxFBBVGVxpb3im5Ip33DhIsVDVeW20jQW+nDXSCRPw2omzSWkBnJZqO6ovHIppyQf/zj+pd7blOMtGMo5zLEfpPNNXw=="


def decode_graph6(s):
    order = ord(s[0]) - 63
    assert order == 42 and len(s) == 1 + (order * (order-1)//2 + 5)//6
    chunks = [ord(c)-63 for c in s[1:]]
    assert all(0 <= k < 64 for k in chunks)
    g = [0]*order
    k = 0
    for j in range(order):
        for i in range(j):
            if chunks[k//6] & (32 >> (k%6)):
                g[i] |= 1 << j
                g[j] |= 1 << i
            k += 1
    return g


def monochrome_seed_check(g):
    checked = 0
    for t in combinations(range(len(g)), 5):
        first = bool(g[t[0]] & (1 << t[1]))
        if all(bool(g[i] & (1 << j)) == first for i,j in combinations(t, 2)):
            raise ValueError(('monochromatic donor 5-set',t))
        checked += 1
    assert checked == 850668
    return checked


def induced(g, labels):
    return [sum(1 << j for j, y in enumerate(labels) if g[x] & (1 << y)) for x in labels]


def complement(g):
    full = (1 << len(g))-1
    return [full ^ r ^ (1 << i) for i,r in enumerate(g)]


def clique_on(g, vertices):
    return all(g[i] & (1 << j) for i,j in combinations(vertices,2))


def legal_masks(g):
    """Enumerate masks by rejecting a forbidden 4-clique at its greatest index."""
    n = len(g)
    red = [[] for _ in g]
    blue = [[] for _ in g]
    comp = complement(g)
    for a,b,c,d in combinations(range(n),4):
        triple = (1<<a) | (1<<b) | (1<<c)
        if clique_on(g, (a,b,c,d)):
            red[d].append(triple)
        if clique_on(comp, (a,b,c,d)):
            blue[d].append(triple)

    def extend(d, mask):
        if d == n:
            yield mask
            return
        if all((mask & t) != t for t in red[d]):
            yield from extend(d+1, mask | (1<<d))
        if all(mask & t for t in blue[d]):
            yield from extend(d+1, mask)
    return sorted(extend(0,0))


def triangle_test(g):
    """Look for three vertices linked by three edges internal to a given mask."""
    @lru_cache(maxsize=8192)
    def test(mask):
        while mask:
            b = mask & -mask
            mask ^= b
            later = mask & g[b.bit_length()-1]
            while later:
                w = later & -later
                later ^= w
                if later & g[w.bit_length()-1]:
                    return True
        return False
    return test


def traces(g, core):
    return {x:sum(1<<j for j,y in enumerate(core) if g[x] & (1<<y))
            for x in range(len(g)) if x not in core}


def arbitrary_boundary(g):
    h = induced(g, CORE)
    full = (1 << len(h))-1
    masks = legal_masks(h)
    coloring = decompress(base64.b64decode(COLORS,validate=True))
    assert len(masks) == len(coloring)
    q = 42-len(h)
    assert set(coloring) == set(range(q))
    groups = [[] for _ in range(q)]
    for m,c in zip(masks,coloring):
        groups[c].append(m)
    red_triangle = triangle_test(h)
    blue_triangle = triangle_test(complement(h))
    checked = 0
    for group in groups:
        for i,a in enumerate(group):
            for j in range(i+1):  # includes self: repeated copies would also fail
                b = group[j]
                if not (red_triangle(a & b) and blue_triangle(full ^ (a | b))):
                    raise ValueError(('compatible masks in one color class',a,b))
                checked += 1
    color_of = dict(zip(masks,coloring))
    assert sorted(color_of[m] for m in traces(g,CORE).values()) == list(range(q))
    return len(masks), [len(t) for t in groups], checked


def fixed_cut(g):
    core = tuple(range(22))
    h = induced(g,core)
    blue = complement(h)
    full = (1 << 22)-1
    old = traces(g,core)
    masks = legal_masks(h)
    red_triangle = triangle_test(h)
    blue_triangle = triangle_test(blue)
    survivors = [m for m in masks
                 if all(not (red_triangle(m & a) and blue_triangle(full ^ (m | a)))
                        for a in old.values())]
    # Each listed core triangle forces its named pair to be red.
    # For both masks, core edge 17--18 completes red triangle 25,26,42.
    triangles = {
        0x6c238: ((2,3,10), (2,8,10), (7,12,20)),
        0x63134: ((2,3,10), (6,14,21), (3,9,10)),
    }
    assert len(masks) == 79361 and set(survivors) == set(triangles)
    for m, witnesses in triangles.items():
        rows = (old[25], old[26], m)
        for (a,b), trio in zip(combinations(rows,2), witnesses):
            assert clique_on(blue,trio)
            assert all(not (a|b) & (1<<i) for i in trio)
        assert clique_on(h,(17,18))
        assert all(a & (1<<17) and a & (1<<18) for a in rows)
    return len(masks), [hex(m) for m in survivors]


def main():
    assert sha256(DONOR.encode('ascii')).hexdigest() == '7fda67be9b2d99b376c0f4e8188edf004599e64d5541331fbdd2d599246a067d'
    g = decode_graph6(DONOR)
    assert sum(bin(a).count('1') for a in g)//2 == 425
    print('Verified seed five-sets:',monochrome_seed_check(g))
    print('Core, legal masks, class sizes, verified same-class pairs including loops:')
    print(CORE,arbitrary_boundary(g))
    print('22-core mask count and survivors eliminated by forced red 5-sets:',fixed_cut(g))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python without optimization to run the assertions.')
    main()
