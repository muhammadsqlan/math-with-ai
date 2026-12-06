"""Rule out a mixed-color single doubled edge by exact degree-profile cuts.
The monochromatic single-edge case and two-edge upper bound are Theorem 15
of Grzelec–Madaras–Onderko–Soták, arXiv:2405.13893v2.
"""
from itertools import combinations

def survives(n, degrees):
    left=list(degrees)
    masks=[0]*n
    for i,j in combinations(range(n),2):
        ri,rj=degrees[i],degrees[j]
        if j==1:
            if ri==rj: return False
            left[i]-=1
            left[j]-=1
            continue
        bi=n-1+(i<2)-ri
        bj=n-1+(j<2)-rj
        if ri==rj:
            if bi==bj: return False
        elif bi==bj:
            left[i]-=1
            left[j]-=1
        else:
            masks[i]|=1<<j
            masks[j]|=1<<i
    if sum(left)%2 or any(not 0<=x<=m.bit_count() for x,m in zip(left,masks)):
        return False
    for s in range(1,1<<n):
        need=cap=0
        for i,(d,m) in enumerate(zip(left,masks)):
            t=(m&s).bit_count()
            if s>>i&1:
                need+=d
                cap+=t
            else:
                cap+=min(d,t)
        if need>cap:
            return False
    return True

for n in range(6,11):
    total=0
    for uv in combinations(range(1,n),2):
        for reg in combinations(range(n),n-2):
            total+=1
            assert not survives(n,uv+reg),(n,uv,reg)
    print(n,total)
