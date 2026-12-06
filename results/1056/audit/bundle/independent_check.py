from functools import cache
from itertools import combinations, product

@cache
def trees(m):
    if m == 0:
        return ((),)
    return tuple((u,v) for a in range(m) for u in trees(a) for v in trees(m-1-a))

def addresses(t, root=1):
    if not t: return frozenset()
    return frozenset((root,)) | addresses(t[0],2*root) | addresses(t[1],2*root+1)

def tree(S, i=1):
    return (tree(S,2*i),tree(S,2*i+1)) if i in S else ()

@cache
def deficit(t):
    if not t: return (1,)
    p,q = map(deficit,t)
    return tuple(sum(x*y for i,x in enumerate(p) for j,y in enumerate(q) if i+j+1 >= r)
                 for r in range(len(p)+len(q)))

def literal(t):
    # All weak compositions of m, with a final slack slot. Subtree inequalities
    # are checked directly on labels at the internal addresses of this representative.
    vertices = sorted(addresses(t))
    m = len(vertices)
    sub = [[i for i,v in enumerate(vertices)
            if v.bit_length() >= u.bit_length() and
            (v >> (v.bit_length()-u.bit_length())) == u] for u in vertices]
    out = [0]*(m+1)
    for bars in combinations(range(2*m),m):
        seats = (-1,)+bars+(2*m,)
        values = [b-a-1 for a,b in zip(seats,seats[1:])]
        if all(sum(values[i] for i in row) <= len(row) for row in sub):
            out[values[-1]] += 1
    return tuple(out)

def unord(t):
    return tuple(sorted(map(unord,t)))

reps = {unord(t) for m in range(8) for t in trees(m)}
assert all(literal(t) == deficit(t) for t in reps)
print("direct label profiles through 8 leaves:",len(reps))

supply = [(addresses(t),deficit(t)) for m in range(7) for t in trees(m)]
pairs = thresholds = incomparable = 0
for (a,ga),(b,gb) in product(supply,repeat=2):
    u,v = deficit(tree(a|b)),deficit(tree(a&b))
    saw_strict = False
    for s in range(len(ga)+len(gb)-1):
        raw = aligned = 0
        for i in range(s+1):
            j = s-i
            if i < len(ga) and j < len(gb): raw += ga[i]*gb[j]
            if i < len(u) and j < len(v): aligned += u[i]*v[j]
            assert aligned <= raw
            thresholds += 1
        if aligned < raw: saw_strict = True
    if a-b and b-a:
        incomparable += 1
        assert saw_strict
    pairs += 1
print("ordered pairs, prefix inequalities, incomparable strict pairs:",pairs,thresholds,incomparable)

print("four-leaf balanced and comb deficits:",deficit((((),()),((),()))),deficit(((),((),((),())))))
