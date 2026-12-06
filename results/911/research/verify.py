"""Check the fixed certificate and its worked example using exact integers."""
import json
from itertools import combinations

def verify():
    p=(4,8,8,14,18,20,21,35,0)
    q=(0,1,2,1,6,10,19,38,56)
    groups=[]
    for n in range(1,10):
        for s in combinations(range(9),n):
            groups.append((tuple(i+1 for i in s),sum(p[i] for i in s),sum(q[i] for i in s)))
    det=[abs(a*d-b*c) for (_,a,b),(_,c,d) in combinations(groups,2)]
    matches=[s for s,x,y in groups if 52*y==14*x]
    out=dict(first=sum(p),second=sum(q),borrowed=sum(map(max,zip(p,q))),
             nonempty=len(groups),comparisons=len(det),collisions=det.count(0),
             smallest_absolute_determinant=min(det),worked_example=matches)
    assert tuple(out.values())==(128,133,187,511,130305,0,1,[(2,5)])
    assert 692-5*sum(p)==52 and 679-5*sum(q)==14
    return out

if __name__=="__main__":
    print(json.dumps(verify(),indent=2))
