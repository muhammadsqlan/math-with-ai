# SOLVED

## Seven colors suffice for every generalized Petersen graph of inner step four

**Theorem.** For every integer $n\ge 9$, the strong chromatic index of $P(n,4)$ is at most seven. Equivalently, its entire edge set can be partitioned into at most seven induced matchings.

Yang and Wu's Conjecture 5.1 asks for this bound for $k\ge4$ and $n>2k$. The theorem here settles its upper-bound clause for $k=4$. The conjecture also asks whether only finitely many orders require seven colors for each fixed step. Yang and Wu determined the index for $1\le k\le3$. Chen, Miao and Zhou proved the upper bound nine for all $k\ge4$ and $n>2k$. [Yang and Wu, §5, Conjecture 5.1](https://doi.org/10.1016/j.amc.2017.10.047) · [Chen, Miao and Zhou, §1, Theorem 1](https://www.mdpi.com/2227-7390/8/8/1265)

I searched for strong edge colorings, strong chromatic index bounds, partitions into induced matchings, and colorings of squared line graphs, under both $P(n,4)$ and $GP(n,4)$. I found no earlier proof of the uniform step-four bound. Some individual orders already follow from Yang and Wu. If $4j\equiv\pm1\pmod n$, swapping the rings and multiplying indices by $j$ gives an isomorphism from $P(n,4)$ to $P(n,j)$. This applies at $(n,j)=(9,2),(11,3),(13,3)$. [Yang and Wu](https://doi.org/10.1016/j.amc.2017.10.047)

## Proof

Write the edges as $O_i=u_i u_{i+1}$, $I_i=v_i v_{i+4}$, and $S_i=u_i v_i$, with indices modulo $n$. Column $i$ specifies their three colors $(o_i,h_i,s_i)$, in that order.

For each edge, the five distinct edges incident to its two endpoints must receive distinct colors. This condition is also sufficient. Two edges that share an endpoint both belong to the five for either of them. If an edge joins an endpoint of one to an endpoint of the other, both belong to the five for that joining edge. Thus it suffices to check these three lists for every cyclic starting index $r$.

| Central edge | Colors that must be pairwise distinct |
|---|---|
| $O_{r+1}$ | $o_r, o_{r+1}, o_{r+2}, s_{r+1}, s_{r+2}$ |
| $I_{r+4}$ | $h_r, h_{r+4}, h_{r+8}, s_{r+4}, s_{r+8}$ |
| $S_{r+4}$ | $o_{r+3}, o_{r+4}, h_r, h_{r+4}, s_{r+4}$ |

All three tests use only columns $r,\ldots,r+8$. Define the infinite periodic word

$$
P_i=(i,\ i+2,\ i+3)\pmod 7.
$$

At $r=0$ the three lists are $(0,1,2,4,5)$, $(2,6,3,0,4)$, and $(3,4,2,6,0)$. At every other index each list receives a common translation modulo seven. Hence every nine-column window passes.

**Extension lemma.** Suppose a valid cyclic coloring of length $n\ge9$ starts with $P_0,\ldots,P_7$. Prepending $P_0,\ldots,P_6$ gives a valid cyclic coloring of length $n+7$ with the same eight-column prefix.

A nine-column window starting in the prepended block continues into at most eight old columns, all in their prescribed phase of $P$. A window starting in the old word either lies inside it or wraps around. In the latter case, the new first eight columns agree with the old first eight columns, so the window passes the same three tests. The first eight columns of the new word are $P_0,\ldots,P_6,P_0$, as required.

The table in the executable certificate below gives a valid cyclic word for each base size $9\le n\le22$. Sizes 14 and 21 use $P$ throughout. Each of the seven base words of lengths 16 through 22 has the prescribed prefix. For any $n\ge16$, let

$$
b=16+((n-16)\bmod 7),\qquad q=(n-b)/7.
$$

Prepend the seven-column block $q$ times to the base word of length $b$. The extension lemma proves validity for every such $n$. The seven smaller base words cover $9\le n\le15$.

## Executable certificates

Each table line consists of the size followed by its outer, inner, and spoke color strings. The checker tests every pair of edges of the same color directly against the graph's endpoints and adjacency relation. It also checks all seven prefix conditions. The finite witnesses were found by a single-worker color search that selected an uncolored edge with the fewest available colors. The positive certificates can be checked without reproducing that search.

```python
data = """9 012503564 640121630 534642123
10 0123402432 1235215604 4340656156
11 01234061254 22555133406 63401524031
12 012013413654 365550106536 234342020421
13 0120125145634 5534301221455 2343460603201
15 012012614564034 545430102201666 234345350323515
16 0123456013453456 2345601245601634 3456012352060121
17 01234560135623025 23456012566131231 34560123420404564
18 012345601250126345 234560124501234500 345601235636345012
19 0123456012361406345 2345601235640231260 3456012346505325101
20 01234560243124024365 23456012366401211200 34560123150653536012
22 0123456023456103623645 2345601234664345211230 3456012315010254150102"""
seeds = {int(n): (o, h, s) for n, o, h, s in
         (line.split() for line in data.splitlines())}

def period(n):
    return tuple("".join(str((i + d) % 7) for i in range(n)) for d in (0, 2, 3))

def seed(n):
    return period(n) if n in (14, 21) else seeds[n]

def coloring(n):
    assert n >= 9
    if n < 16:
        return seed(n)
    b = 16 + (n - 16) % 7
    q = (n - b) // 7
    return tuple(block * q + tail for block, tail in zip(period(7), seed(b)))

def verify(n, rows):
    assert all(len(row) == n and set(row) <= set("0123456") for row in rows)
    o, h, s = rows
    edges = [(i, (i+1) % n, o[i]) for i in range(n)]
    edges += [(n+i, n+(i+4) % n, h[i]) for i in range(n)]
    edges += [(i, n+i, s[i]) for i in range(n)]
    graph = {frozenset((a, b)) for a, b, _ in edges}
    from itertools import combinations
    for (a, b, c), (x, y, d) in combinations(edges, 2):
        if c == d:
            assert all(v != z and frozenset((v, z)) not in graph
                       for v in (a, b) for z in (x, y))

assert all(tuple(row[:8] for row in seed(n)) == period(8) for n in range(16, 23))
for n in range(9, 65):
    verify(n, coloring(n))
print("56 graphs passed, including all 14 bases. All 7 common prefixes passed.")
```

I executed this Python check for all 56 orders from 9 to 64. The universal assertion follows from the extension lemma and is also checked in Lean.

## Lean 4 verification

The standalone source uses only `import Init` from Lean 4.36.0. The graph has two vertex constructors and three edge constructors indexed by `Fin n`. The function `ends` assigns the actual graph endpoints. In `Strong c`, every pair of distinct edges meeting a common middle edge must receive different colors. Choosing one member of an incident pair as the middle edge includes ordinary proper edge coloring. The target is

```lean
PetersenFour.seven_strong (n : Nat) (hn : 9 ≤ n) :
  ∃ c : PetersenFour.Edge n → Fin 7, PetersenFour.Strong c
```

The file proves the extension, checks the finite witnesses with kernel-reduced `decide`, and proves that the window conditions imply the endpoint definition of a strong coloring. The installed Lean checker accepted the theorem. Its axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. [Download the complete Lean proof](/workspace/shared/math-open-100-20261130/lean/PetersenFour308.lean)

To reproduce on the shared machine from `/workspace/shared/math-open-100-20261130`, run the following headroom check and bounded single-CPU verification.

```sh
timeout 10s nice -n 14 prlimit --as=134217728 --cpu=8 -- python resources.py |
  python -c 'import json,sys; sys.exit(0 if json.load(sys.stdin)["launch_safe"] else 85)' &&
timeout 55s nice -n 14 taskset -c 0 prlimit --as=4294967296 --cpu=45 --core=0 -- \
  env LEAN_NUM_THREADS=1 MIMALLOC_ARENA_RESERVE=32768 \
      MIMALLOC_ALLOW_LARGE_OS_PAGES=0 MIMALLOC_ARENA_EAGER_COMMIT=0 \
  lean/lean-4.36.0-linux/bin/lean -j1 -s4096 -M1536 -DElab.async=false \
  lean/PetersenFour308.lean
```
