SOLVED

**The maximum is 597 hexagons.** One placement of all 22 free pentahexes encloses a single 597-cell region. A boundary-area inequality excludes every placement with a region of 598 or more cells.

The step that closes the one-cell gap is to account for two piece-boundary segments lying in the same 60-degree sector. Their combined area loss depends on both segments. After the individual piece bounds are applied, only five cases can reach 598. The unavoidable joint loss excludes all five.

**Priority is provisional as of December 1, 2026.** The 2024 workshop paper identifies the 22-pentahex maximum as unknown. Section 8 of *Optimal Polyomino Fences* poses the same question in both arXiv v1 and the November 30 author manuscript. The closest published optimum on the hexagonal tiling is 35 for all seven **tetrahexes**. I found no public result determining the pentahex optimum in the citation, preprint, author-page, and equivalent-formulation searches. The reference-polygon construction below builds on the authors’ method. [Workshop paper, §3.6](https://arxiv.org/html/2411.10207v1#S3.SS6) · [Open problem, §8](https://arxiv.org/html/2611.16883v1#S8) · [November 30 manuscript, p. 48](https://page.mi.fu-berlin.de/rote/Papers/pdf/Optimal%2Bpolyomino%2Bfences.pdf#page=48) · [Published tetrahex theorem](https://doi.org/10.1515/dmvm-2025-0056)

### 1. From a fence to a closed polygon

Use axial coordinates with counterclockwise neighbor directions
\[
 d_0,\ldots,d_5=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)).
\]
In determinant area in these coordinates, each hexagonal cell has area one.

Let \(R\) be any bounded free component. There is a simple closed curve enclosing \(R\) which visits each of a subset of the pieces once, passing between consecutive pieces at a shared-edge midpoint. Here are the details needed for fences with branches or multiple contacts.

The outer boundary of \(R\) gives a closed walk in occupied cells winding once around a chosen cell center of \(R\). Push its edges toward the centers of the neighboring occupied cells. Two distinct consecutive occupied cells at a tiling vertex share an edge, since only three cells meet there. Each pentahex is a disk. Its boundary has degree two at every boundary vertex, and the certificate below checks that it has one boundary cycle. Within each visited piece, replace passages by paths through a fixed interior point, using fixed paths from that point to contact midpoints. This preserves winding. Decompose the resulting walk in the piece-contact multigraph into simple cycles. Winding is additive, so one cycle has nonzero winding. Join its two distinct contact midpoints in each piece by a simple interior arc. These arcs form a Jordan curve because the pieces have disjoint interiors and the cycle visits each piece once. Orient it counterclockwise. The entire connected region \(R\) lies inside it.

For a passage from midpoint \(a_i\) to midpoint \(b_i\), put \(v_i=2(b_i-a_i)\). Let \(z_i/72\) be the signed area of the clockwise piece-boundary arc from \(a_i\) to \(b_i\), closed by the chord back to \(a_i\). An unused piece contributes \(v_i=0,\ z_i=0\). Let \(Q\) be the polygon of doubled contact midpoints. Then
\[
 |R|\ \le\ \frac{A_{\rm signed}(Q)}4+\frac1{72}\sum_i z_i. \tag{1}
\]
Indeed, subtract from the Jordan interior the portion of each visited piece to the left of its interior arc. These portions are disjoint in area and contain no cell of \(R\). In the signed-area integral this replaces each interior arc by the clockwise piece-boundary arc. Replacing the latter by its chord gives the displayed correction. The factor \(1/4\) undoes the doubling of coordinates.

We may upper-bound \(A_{\rm signed}(Q)\) using the polygon with its edge vectors sorted counterclockwise. To verify this even for a self-intersecting \(Q\), take an ordering of maximal signed area. Swapping consecutive blocks with vector sums \(u,v\) changes the area by \(-\det(u,v)\). Hence every triple of vertices in cyclic order has nonnegative orientation in a maximizing ordering. In the noncollinear case this gives a single counterclockwise traversal of the convex boundary, with collinear edges allowed. In the collinear case the signed area is zero. This also gives the direction-sorting fact used in the source paper. [Reference polygons, §4.1](https://arxiv.org/html/2611.16883v1#S4.SS1)

### 2. The loss inside a sector

Write the dihedral type of each vector as \((x_i,y_i)\) with \(x_i\ge y_i\ge0\). Put
\[
 L=\sum_i(x_i+y_i),\qquad Y=\sum_i y_i,\qquad Z=\sum_i z_i.
\]
A vector strictly in sector \(k\) has the form \(a_i d_k+b_i d_{k+1}\), with \((a_i,b_i)\) equal to either ordering of \((x_i,y_i)\).

Expand each such vector into its two axial steps and move all \(d_k\)-steps before all \(d_{k+1}\)-steps in that sector. The result is a closed equiangular hexagon \(H\), allowing zero side lengths. The expansion of one vector adds \(a_i b_i/2\) to the area. For every pair in the same sector the subsequent reordering adds
\[
 \min(a_i b_j,b_i a_j).
\]
This follows directly from the determinant and the angular order of the two vectors. Write \(C\) for the sum of these pair costs over the six sectors.

The side lengths \(\ell_0,\ldots,\ell_5\) of \(H\) sum to \(L\), and \(A(H)\le L^2/12\). For an algebraic verification let \(t=\ell_0-\ell_3=\ell_2-\ell_5=\ell_4-\ell_1\), as follows from closure, and put \(u=(\ell_0+\ell_3)/2,\ v=(\ell_1+\ell_4)/2,\ w=(\ell_2+\ell_5)/2\). Shoelace gives
\[
 A(H)=uv+vw+wu-t^2/4\le (u+v+w)^2/3=L^2/12.
\]
Equation (1) now gives
\[
 144|R|\ \le\ 3L^2-18\sum_i x_i y_i+2Z-36C. \tag{2}
\]

For a first bound, each pair cost is at least \(y_i y_j\). If \(Y_k\) is the sum of the \(y_i\) in sector \(k\), then \(\sum_kY_k^2\ge Y^2/6\). Thus, with \(f_i=2z_i-18y_i(x_i-y_i)\),
\[
 144|R|\le 3L^2-3Y^2+\sum_i f_i. \tag{3}
\]

### 3. The five cases

For each piece enumerate all ordered pairs of distinct exposed edge midpoints. For each type \((x,y)\), keep the largest correction \(z\) and add the unused option. This gives 500 table entries across the 22 pieces. For piece \(i\) define
\[
 m_i=\max(x+y),\qquad
 q_i=\max_{x+y=m_i}(f-198y),\qquad
 u_i=\max\bigl(531(x+y)+f-198y\bigr).
\]
The finite certificate gives
\[
 \sum m_i=178,\qquad \sum q_i=-12096,\qquad \sum u_i=82422.
\]
The individual \(m_i\) are five 6s, eleven 8s and six 10s.

If \(L\le177\), use \(3L^2\le531L\) and \(-3Y^2\le3267-198Y\) in (3). This gives \(144|R|\le85689<86112=144\cdot598\).

It remains to consider \(L=178\), when every piece must attain its own \(m_i\). Define its deficit \(\delta_i=q_i-(f_i-198y_i)\). Completing the square in (3) gives
\[
 144|R|\le86223-\sum_i\delta_i-3(Y-33)^2.
\]
For a 598-cell region every individual deficit must therefore be at most 111. The piece tables give exactly these possibilities:

| Number of pieces | Permitted \((y_i,\delta_i)\) using the best correction |
|---:|---|
| 10 | \((0,0)\) |
| 3 | \((5,0)\) |
| 9 | \((2,0)\) or \((3,12)\) |

Let \(j\) of the nine variable pieces choose \(y_i=3\). Then \(Y=33+j\), \(\sum\delta_i\ge12j\), and \(j\ge5\) is already excluded. Also \(\sum f_i\le-5562+186j\).

For the remaining cases return to the pair cost in (2). A vector with \(y_i=2\) has \(x_i\ge4\), since its length \(m_i=x_i+y_i\) is at least six. Entrywise decreasing the coordinates of a pair can only decrease its cost. We may therefore use the three smaller types \((4,2),(3,3),(5,5)\), with respective multiplicities \(9-j,j,3\).

For one sector containing \(a,b,c\) vectors of those types, write \(T(n)=n(n-1)/2\). Its minimum pair cost is
\[
 P(a,b,c)=4T(a)+4\!\left[T(\lfloor a/2\rfloor)+T(\lceil a/2\rceil)\right]
 +6ab+10ac+9T(b)+15bc+25T(c).
\]
Two \((4,2)\)-type vectors cost four in opposite orientations and eight in the same orientation, so balancing the two orientations minimizes their contribution. The other two types have equal coordinates, making every remaining pair cost immediate.

Minimize the sum of \(P\) over distributions of the inventory among six sectors. This relaxation allows every distribution and both orientations. Substitution in (2) gives the following integer bounds.

| \(j\) | Minimum six-sector cost | Upper bound on \(144|R|\) |
|---:|---:|---:|
| 0 | 42 | 85,980 |
| 1 | 44 | 86,004 |
| 2 | 46 | 86,028 |
| 3 | 48 | 86,052 |
| 4 | 51 | 86,040 |

All five are below 86,112. This proves **every** fence has score at most 597. The placement in the certificate attains 597.

### 4. Executable certificate

The two blocks form one standard-library Python program. Block 1 verifies the placement, including the complete inventory, and computes the local arc tables. In a row \((a,b,m)\), bit \(j\) occupies \((a+(j\bmod5),b+\lfloor j/5\rfloor)\).

```python
from collections import Counter
from functools import cache
from itertools import product

D = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
rows = [
    (-2,-2,0x1843), (-4,-5,0x1c42), (-5,-8,0x1c44), (-4,-11,0xc46),
    (-3,-16,0x108444), (0,-21,0x108888), (4,-25,0x884c), (8,-28,0xc4c),
    (12,-31,0x5c2), (16,-31,0x8e4), (19,-31,0x1e8), (23,-30,0x10c3),
    (25,-27,0x865), (25,-24,0xc86), (26,-21,0x8461), (25,-17,0x8846),
    (22,-13,0x19084), (18,-9,0x19108), (13,-5,0x9910), (9,-1,0xec),
    (4,0,0x1f), (1,0,0x67)
]

def nbr(p):
    x, y = p
    return [(x+a, y+b) for a,b in D]

def norm(s):
    a, b = min(s)
    return tuple(sorted((x-a, y-b) for x,y in s))

def orbit(s):
    result = set()
    for _ in range(6):
        result.add(norm(s))
        result.add(norm([(y,x) for x,y in s]))
        s = [(-y,x+y) for x,y in s]
    return result

def components(s):
    left = set(s)
    while left:
        p = left.pop()
        block, stack = {p}, [p]
        while stack:
            for q in nbr(stack.pop()):
                if q in left:
                    left.remove(q)
                    block.add(q)
                    stack.append(q)
        yield block

fixed = {((0,0),)}
for _ in range(4):
    fixed = {norm((*s,p)) for s in fixed for a in s for p in nbr(a) if p not in s}
classes = {min(orbit(s)) for s in fixed}
pieces = [{(a+j%5,b+j//5) for j in range(25) if mask>>j & 1}
          for a,b,mask in rows]
assert len(pieces) == len(classes) == 22
assert {min(orbit(s)) for s in pieces} == classes
assert all(len(s)==5 and len(list(components(s)))==1 for s in pieces)
fence = set.union(*pieces)
assert len(fence)==110 and len(list(components(fence)))==1
box = set(product(range(-6,29), range(-32,3)))
assert all(-6<x<28 and -32<y<2 for x,y in fence)
assert sorted(((-6,-32) in s,len(s)) for s in components(box-fence)) == [
    (False,597), (True,518)]

# Cell vertices in coordinates multiplied by six.
V = ((2,2),(-2,4),(-4,2),(-2,-2),(2,-4),(4,-2))

def det(p,q):
    return p[0]*q[1] - p[1]*q[0]

def typ(x,y):
    for _ in range(6):
        if x>=0 and y>=0:
            return max(x,y), min(x,y)
        x,y = -y,x+y
    raise AssertionError

def options(shape):
    best = {(0,0): 0}
    for s in orbit(shape):
        edges = set()
        for x,y in s:
            vertices = [(6*x+a,6*y+b) for a,b in V]
            edges.update((v,vertices[i-1]) for i,v in enumerate(vertices))
        boundary = {e for e in edges if e[::-1] not in edges}
        nxt = dict(boundary)
        assert len(nxt)==len(boundary)==len(set(nxt.values()))
        p = start = min(nxt)
        poly = []
        while True:
            q = nxt[p]
            poly.extend((p, ((q[0]+p[0])//2,(q[1]+p[1])//2)))
            p = q
            if p==start:
                break
        assert len(poly)==2*len(boundary)
        assert sum(det(p,poly[(i+1)%len(poly)])
                   for i,p in enumerate(poly)) == -360
        for i in range(1,len(poly),2):
            a = p = poly[i]
            z = 0
            for d in range(1,len(poly)):
                q = poly[(i+d)%len(poly)]
                z += det(p,q)
                p = q
                if d%2==0:
                    x,y = q[0]-a[0], q[1]-a[1]
                    assert x%3==y%3==0
                    v = typ(x//3,y//3)
                    best[v] = max(best.get(v,-10**9), z+det(q,a))
    return best

tabs = [options(s) for s in sorted(classes)]
assert sum(map(len,tabs)) == 500
```

Block 2 verifies the local bounds and the six-sector minimization.

```python
def weight(x,y,z):
    return 2*z - 18*y*(x-y) - 198*y

lengths, tops, caps = [], [], []
choices = Counter()
for tab in tabs:
    m = max(x+y for x,y in tab)
    q = max(weight(x,y,z) for (x,y),z in tab.items() if x+y==m)
    u = max(531*(x+y)+weight(x,y,z) for (x,y),z in tab.items())
    near = tuple(sorted((y,q-weight(x,y,z)) for (x,y),z in tab.items()
                        if x+y==m and q-weight(x,y,z)<=111))
    lengths.append(m)
    tops.append(q)
    caps.append(u)
    choices[near] += 1

assert Counter(lengths) == {6:5, 8:11, 10:6}
assert sum(caps)==82422 and sum(tops)==-12096
assert choices == {((0,0),):10, ((5,0),):3, ((2,0),(3,12)):9}

def T(n):
    return n*(n-1)//2

def one(a,b,c):
    return (4*T(a) + 4*(T(a//2)+T(a-a//2)) + 6*a*b + 10*a*c
            + 9*T(b) + 15*b*c + 25*T(c))

@cache
def bins(k,a,b,c):
    if k==1:
        return one(a,b,c)
    return min(one(r,s,t) + bins(k-1,a-r,b-s,c-t)
               for r in range(a+1) for s in range(b+1) for t in range(c+1))

for j in range(5):
    a,b,c = 9-j,j,3
    cost = bins(6,a,b,c)
    upper = 3*178**2 - 5562 + 186*j - 18*(4*a+9*b+25*c) - 36*cost
    assert upper < 144*598
    print(j, cost, upper)
```

### Verification and Lean 4 scope

I ran the Python checks, including a separate calculation retaining the best correction for every attainable \((L,Y)\). That calculation visited 7,597 states and independently reduced the target to the same five cases. Lean 4.36.0 independently evaluated the six-sector recurrence and passed a `#guard` for `[42, 44, 46, 48, 51]`. The Lean check covers those five minima. The geometric reduction and full extremal theorem are proved above in writing. Computations used one pinned low-priority CPU worker, bounded memory and time, and the shared resource preflight.

The full formalization target is `IsGreatest (Set.range score) 597`, where the domain of `score` is the subtype of legal fences. Define cells as `Int × Int`, adjacency by `D`, and pieces as connected five-element `Finset`s modulo translation and the displayed dihedral action. Define `score` by flood fill in the occupied bounding rectangle padded by one cell. The proof obligations are the padding lemma, the separating contact-cycle lemma, inequality (1), the block-swap sorting lemma, the sector determinant identity, and reflection of the finite certificate. Finite sets, graph paths, integer arithmetic, shoelace area, and polygonal Jordan separation suffice. The executed sector recurrence used only `Init`.

The shared results directory remains mounted read-only. This reply is the self-contained result for `results/1003.md`.