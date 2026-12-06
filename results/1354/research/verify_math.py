"""Independent finite checks for the construction displayed in the film and the local proof."""
from collections import Counter
from itertools import combinations
from math import comb
from common import bound

def examine(n,edges):
    nbr=[set() for _ in range(n)]
    for a,b in edges:
        assert 0<=a<b<n
        nbr[a].add(b)
        nbr[b].add(a)
    assert {len(v) for v in nbr}=={8}
    triangles=sum(b in nbr[a] and c in nbr[a] and c in nbr[b] for a,b,c in combinations(range(n),3))
    paths=sum(b not in nbr[a] for v in nbr for a,b in combinations(v,2))
    assert 28*n==3*triangles+paths
    return triangles,paths

def check_graphs():
    A,B=range(8),range(8,16)
    base=set(combinations(A,2))|set(combinations(B,2))
    base.update((i,i+8) for i in range(4))
    base.update((i,16) for i in (*range(4,8),*range(12,16)))
    other={(a,b) for a in A for b in B if not (a<4 and b==a+8)}
    other.update((a,16) for a in (*range(4),*range(8,12)))
    assert set(combinations(range(17),2))-base==other
    assert examine(17,other)[0]==12
    for m in range(5):
        n=17+9*m
        graph=base.copy()
        for i in range(m):
            graph.update(combinations(range(17+9*i,26+9*i),2))
        assert examine(n,graph)==(124+84*m,104)
        print("explicit n, triangles, paths:",n,*examine(n,graph))
    assert comb(8,3)*2+2*comb(4,2)==124 and comb(9,3)==84
    assert [(26-10*c)%9 for c in range(3)]==[8,7,6]
    assert all(j*(9-j)>=8 for j in range(1,9))

def partitions(stubs):
    blocks=[]
    lab=[]
    def visit(i):
        if i==len(stubs):
            yield tuple(lab)
            return
        x=stubs[i]
        for j in range(len(blocks)+1):
            new=j==len(blocks)
            if new:
                blocks.append(set())
            if x not in blocks[j]:
                blocks[j].add(x)
                lab.append(j)
                yield from visit(i+1)
                lab.pop()
                blocks[j].remove(x)
            if new:
                blocks.pop()
    yield from visit(0)

def lower(missing,stubs,labels):
    n=10+max(labels)
    adj=[set() for _ in range(n)]
    def join(a,b):
        adj[a].add(b)
        adj[b].add(a)
    for a,b in combinations(range(9),2):
        if (a,b) not in missing: join(a,b)
    for x,y in zip(stubs,labels): join(x,9+y)
    for a,b in combinations(range(9,n),2): join(a,b)
    assert all(len(u)==8 for u in adj[:9])
    return sum(b not in adj[a] for row in adj[:9] for a,b in combinations(row,2))

def check_local():
    outcomes={}
    qty=0
    for s in (2,3):
        for miss in combinations(combinations(range(6),2),s):
            stubs=[x for edge in miss for x in edge]
            shape=tuple(sorted(Counter(stubs).values(),reverse=True))
            for ids in partitions(stubs):
                val=lower(miss,stubs,ids)
                exceptional=s==2 and shape==(1,1,1,1) and len(set(ids))==1
                assert val==34 if exceptional else val>=(36 if s==2 else 39)
                qty+=1
                outcomes[shape]=min(outcomes.get(shape,1000),val)
    assert qty==58380
    print("Boundary partitions checked:",qty,"type minima:",outcomes)

if __name__=="__main__":
    bound()
    check_graphs()
    check_local()
