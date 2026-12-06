"""Independent graph traversal for the local proof certificate and depicted examples."""
from collections import deque
from functools import lru_cache

def weight(m,c):
    d = min(c,m-1-c)
    return 5 if d==0 else 2 if d==1 else 3

def cells(m):
    return [(c,r) for c in range(m) for r in range(4)]

def ball(m,center,radius):
    dist = {center:0}
    todo = deque([center])
    while todo:
        c,r = todo.popleft()
        if dist[c,r]==radius:
            continue
        for v in ((c,(r+1)%4),(c,(r-1)%4),(c-1,r),(c+1,r)):
            if 0<=v[0]<m and v not in dist:
                dist[v] = dist[c,r]+1
                todo.append(v)
    return set(dist)

def towers(m):
    assert m%6 in (0,4)
    pattern = [(c,2*((c//3)%2),2) for c in range(0,m,3)]
    if m%6==0:
        pattern.append((m-1,0,1))
    return pattern

def check():
    table=[(17,29),(14,35),(14,35),(15,35),(15,36)]
    for m in (9,10,12,100,102,106,108):
        for v in cells(m):
            c,r=v
            got=tuple(sum(weight(m,i) for i,_ in ball(m,v,k)) for k in (1,2))
            assert got==table[min(c,m-1-c,4)],(m,v,got)
        assert sum(weight(m,c) for c,_ in cells(m))==12*m+8
        if m%6 in (0,4):
            ts=towers(m)
            reached=set().union(*(ball(m,(c,r),s) for c,r,s in ts))
            cost=sum(s for _,_,s in ts)
            assert len(reached)==4*m
            assert cost==4*(m//6)+(1 if m%6==0 else 4)
            assert 18*(cost-1)<12*m+8<=18*cost
    assert [len(ball(9,(4,0),2)&{(i,r) for r in range(4)}) for i in range(2,7)]==[1,3,4,3,1]
    assert len(ball(9,(4,0),1))==5 and len(ball(9,(4,0),2))==12
    assert 18*67==1206 and 12*100+8==1208
    assert 18*68==1224 and 12*102+8==1232
    return 'Local radius weights, matching layouts, 100- and 102-layer budgets: PASS.'
if __name__=='__main__': print(check())
