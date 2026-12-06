from itertools import product, pairwise
from collections import defaultdict
T = [
 [[1,4,7],[10,13,22],[16,19,25]],
 [[2,5,17],[8,14,20],[11,23,26]],
 [[3,9,12],[6,15,18],[21,24,27]]]
P = [6,8,12,14,16,20,22]
def check():
    piles = defaultdict(set)
    piles[()] = set(range(1,28))
    trace = []
    def fire(v, xs):
        xs = tuple(xs)
        assert len(xs) == 3 and xs[0] < xs[1] < xs[2] and set(xs) <= piles[v]
        for c, x in enumerate(xs):
            piles[v].remove(x)
            piles[v+(c,)].add(x)
        trace.append((v,xs))
    for start in range(1,28,3): fire((), range(start,start+3))
    for b,t in enumerate(T):
        for column in zip(*t): fire((b,), column)
    for b,t in enumerate(T):
        for g,row in enumerate(t): fire((b,g), row)
    order = [next(iter(piles[v])) for v in product(range(3), repeat=3)]
    assert all(len(s) == (1 if len(v)==3 else 0) for v,s in piles.items())
    assert sorted(order) == list(range(1,28)) and len(trace) == 27
    fall = [order[p-1] for p in P]
    assert fall == [22,19,17,14,11,9,6] and all(x>y for x,y in pairwise(fall))
    d = []
    for j,x in enumerate(order):
        d.append(1+max((d[i] for i in range(j) if order[i]>x),default=0))
    assert max(d) == 7
    return order, fall, trace
if __name__ == "__main__": print("27 legal firings, exact example:",check()[:2])
