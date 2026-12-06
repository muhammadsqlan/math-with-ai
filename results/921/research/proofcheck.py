"""Recheck the mathematical data that drive the diagrams, with an independent distance DP."""
from itertools import combinations, product

def around(a, b):
    d = abs(a-b)
    return min(d, 11-d)

def witness(n):
    triple = lambda j: tuple((v-j)%11 for v in (4,7,10))
    out = [(0,3,7),(5,9),(2,)] if n%2 == 0 else []
    out.append(triple(0))
    for j in range((n-len(out))//2):
        out.extend([((1-j)%11,),triple(j+1)])
    return out

def verify_math():
    masks = [tuple(r for r in range(11) if a>>r&1) for a in range(2048)]
    inside = lambda a: all(around(r,s)>=3 for r,s in combinations(a,2))
    cols = [a for a in masks if inside(a)]
    assert len(cols)==67 and max(map(len,cols))==3
    free = lambda a: {r for r in range(11) if all(around(r,s)>=2 for s in a)}
    assert free((0,3,6))=={8,9} and free((0,3,7))=={5,9}
    assert free((5,9))-{0,3,7}=={1,2}
    w4 = witness(4)
    assert w4==[(0,3,7),(5,9),(2,),(4,7,10)]
    assert [min(around(r,s) for r,s in product(a,b)) for a,b in zip(w4,w4[1:])]==[2,3,2]
    for n in range(4,61):
        a=witness(n)
        points=[(i,r) for i,col in enumerate(a) for r in col]
        assert len(a)==n and len(points)==2*n+1
        assert all(abs(i-j)+around(r,s)>=3 for (i,r),(j,s) in combinations(points,2))
    near={a:[b for b in cols if set(b)<=free(a)] for a in cols}
    score={(a,b):len(a)+len(b) for a in cols for b in near[a]}
    assert len(score)==815
    transitions={p:[(p[1],c) for c in near[p[1]] if set(c).isdisjoint(p[0])] for p in score}
    assert sum(map(len,transitions.values()))==11111
    maxima=[max(score.values())]
    for _ in range(3,9):
        nxt={}
        for pair,v in score.items():
            for end in transitions[pair]:
                nxt[end]=max(nxt.get(end,0),v+len(end[1]))
        if _==8: assert all(nxt[p]==v+2 for p,v in score.items())
        score=nxt
        maxima.append(max(score.values()))
    assert maxima==[5,7,9,11,13,15,17]
    return {"admissible_columns":len(cols),"two_column_states":len(score),
            "transitions":sum(map(len,transitions.values())),"maxima_n_2_through_8":maxima,
            "witnesses_tested":"4 through 60","four_column_minimum_adjacent_row_distances":[2,3,2]}
if __name__=="__main__":
    import json
    print(json.dumps(verify_math(),indent=2))
