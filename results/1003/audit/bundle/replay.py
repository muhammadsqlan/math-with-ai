#!/usr/bin/env python3
"""Independent verification of the 597-cell pentahex fence. Standard library, Python 3.9+."""
import itertools
import functools
from collections import Counter
from itertools import permutations, product
from math import gcd
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def add(p,q):
    return (p[0]+q[0],p[1]+q[1])
def det(p,q):
    return p[0]*q[1]-p[1]*q[0]
def mul(k,p):
    return (k*p[0],k*p[1])
def sub(p,q):
    return add(p,mul(-1,q))
def form(p):
    v=sorted(map(abs,(*p,-sum(p))))
    return (v[1],v[0])
def images(p):
    cube=(*p,-sum(p))
    return [mul(s,(cube[i],cube[j])) for i,j in permutations(range(3),2) for s in (1,-1)]
def normal(S):
    return tuple(sorted((x-min(p[0] for p in S),y-min(p[1] for p in S)) for x,y in S))
def free(S):
    return min(map(normal,zip(*map(images,S))))
def nbr(p):
    return tuple(add(p,d) for d in D)
def grow():
    shapes={((0,0),)}
    for n in range(2,6):
        shapes={free(s+(q,)) for s in shapes
                for q in set().union(*(nbr(p) for p in s))-set(s)}
        assert len(shapes) == (1,1,3,7,22)[n-1]
        print('free',n,len(shapes))
    return sorted(shapes)
# Build each exposed face directly from the axial normal and adjacent normals.
def tables(s):
    S=set(s)
    successor={}
    for p in S:
        for i,d in enumerate(D):
            if add(p,d) in S: continue
            def vertex(side):
                return add(mul(6,p),mul(2,add(d,D[(i+side)%6])))
            a,b=vertex(+1),vertex(-1)
            m=add(mul(6,p),mul(3,d))
            assert a not in successor and m not in successor
            successor[a]=m
            successor[m]=b
    start=min(successor)
    cycle=[start]
    while successor[cycle[-1]]!=start: cycle.append(successor[cycle[-1]])
    assert len(cycle)==len(successor)
    twice=cycle+cycle+[start]
    prefix=[0]
    for a,b in zip(twice,twice[1:]): prefix.append(prefix[-1]+det(a,b))
    assert prefix[len(cycle)]==-360
    mid=[i for i,p in enumerate(cycle) if all(c%3==0 for c in p)]
    assert len(mid)*2==len(cycle)
    best={(0,0):0}
    for i,j0 in permutations(mid,2):
        j=j0 if j0>i else j0+len(cycle)
        d=sub(twice[j],twice[i])
        assert all(t%3==0 for t in d)
        v=form((d[0]//3,d[1]//3))
        z=prefix[j]-prefix[i]+det(twice[j],twice[i])
        best[v]=max(best.get(v,z),z)
    return best
def witness(shapes):
    data=[
        (-2,-2,0x1843), (-4,-5,0x1c42), (-5,-8,0x1c44), (-4,-11,0xc46),
        (-3,-16,0x108444), (0,-21,0x108888), (4,-25,0x884c), (8,-28,0xc4c),
        (12,-31,0x5c2), (16,-31,0x8e4), (19,-31,0x1e8), (23,-30,0x10c3),
        (25,-27,0x865), (25,-24,0xc86), (26,-21,0x8461), (25,-17,0x8846),
        (22,-13,0x19084), (18,-9,0x19108), (13,-5,0x9910), (9,-1,0xec),
        (4,0,0x1f), (1,0,0x67),
    ]
    parts=[{(x+c%5,y+c//5) for c in range(25) if (mask>>c)&1} for x,y,mask in data]
    assert sorted(free(s) for s in parts)==shapes
    assert all(len(s)==5 for s in parts)
    occupied=set.union(*parts)
    assert len(occupied)==110
    def groups(domain):
        parent={p:p for p in domain}
        def root(p):
            while p!=parent[p]:
                parent[p]=parent[parent[p]]
                p=parent[p]
            return p
        for p in domain:
            for d in D[:3]:
                q=add(p,d)
                if q in domain: parent[root(q)]=root(p)
        by={}
        for p in domain: by.setdefault(root(p),set()).add(p)
        return list(by.values())
    box=set(product(range(-6,29),range(-32,3)))
    rim={p for p in box if p[0] in (-6,28) or p[1] in (-32,2)}
    holes=groups(box-occupied)
    assert len(holes)==2 and len(groups(occupied))==1
    outside,hole=sorted(holes,key=len)
    assert len(hole)==597 and len(outside)==518 and rim<=outside and all(len(groups(s))==1 for s in parts)
    contacts=[{j for j,t in enumerate(parts) if j!=i and any(q in t for p in s for q in nbr(p))} for i,s in enumerate(parts)]
    assert all(len(n)==2 for n in contacts)
    print('one-hole witness, pieces/occupied/exterior/hole/contact degrees',len(parts),len(occupied),len(outside),len(hole),Counter(map(len,contacts)))
    print('hole rows',[(y,min(r),max(r),len(r)) for y in sorted({p[1] for p in hole}) for r in [[x for x,yr in hole if yr==y]]])
    return data
shapes=grow()
data=witness(shapes)
tabs=[tables(s) for s in shapes]
# Reflection plus reversing each ordered pair preserves correction; also verify all 12 images directly.
for s,t in zip(shapes,tabs):
    assert all(tables(h)==t for h in set(map(normal,zip(*map(images,s)))))
print('total tables and maximum possible gain',sum(map(len,tabs)),sum(max(t.values()) for t in tabs))


K=((10,0),(8,2),(8,0),(6,2),(6,0),(5,5),(5,3))
H=(1,2,4,4,5,3,3)
def generators(multiplicities):
    return [g for v,n in zip(K,multiplicities) for g in images(v) if g>(0,0) for _ in range(n)]
def areaG(G):
    return sum(abs(det(g,h)) for g,h in itertools.combinations(G,2))
def weights(G):
    @functools.cache
    def w(v):
        return sum(abs(det(v,g)) for g in G)
    return w
G=generators(H)
w=weights(G)
assert areaG(G)==361644
def passfilter(tabs,U,raylimits): # k = None: no required axial choice
    M=sum(max(map(w,t)) for t in tabs)
    keep={k:[{} for _ in tabs] for k in raylimits}
    for j in range(128):
        l,u=j*M//128,(j+1)*M//128
        target=599*72*U+9*l*u
        rows=[[(v,z,9*(l+u)*w(v)+U*z) for v,z in t.items()] for t in tabs]
        for i,row in enumerate(rows):
            base=0; fixed=0; gains=[]
            for ix,other in enumerate(rows):
                if ix==i: continue
                axial=max((s for v,z,s in other if not v[1]),default=None)
                slant=max((s for v,z,s in other if v[1]),default=None)
                if slant is None: fixed+=1; base+=axial
                elif axial is None: base+=slant
                else: base+=slant; gains.append(axial-slant)
            rest=list(itertools.accumulate(sorted(gains,reverse=True),initial=base))
            for k in raylimits:
                for v,z,s in row:
                    n=0 if k is None else k-int(v[1]==0)-fixed
                    if 0<=n<len(rest) and s+(max(rest) if k is None else rest[n])>=target:
                        keep[k][i][v]=z
    return keep
def primitive(v):
    return (v[0]//gcd(*v),v[1]//gcd(*v))
U0=8*areaG(G)
tabs61=passfilter(tabs,U0,[None])[None]
assert sum(map(len,tabs61))==61
print('first reduction',sum(map(len,tabs61)),sorted({v for t in tabs61 for v in t}))


def anglecmp(r,s):
    h1=(r[1]<0 or r[1]==0 and r[0]<0)
    h2=(s[1]<0 or s[1]==0 and s[0]<0)
    if h1!=h2: return 1 if h1 else -1
    d=det(r,s)
    return -1 if d>0 else int(d<0)
def raygraph(types,G):
    rays=sorted(set(q for v in types for q in images(primitive(v))),key=functools.cmp_to_key(anglecmp))
    W=weights(G)
    def support(r):
        pairs=[mul(-((d>0)-(d<0)),g) for g in G for d in [det(r,g)]]
        return (sum(p[0] for p in pairs),sum(p[1] for p in pairs))
    p={r:support(r) for r in rays}
    edges={}
    for i,r in enumerate(rays):
        for j,s in enumerate(rays):
            d=det(r,s)
            if d>0:
                edges[i,j]=det(sub(p[r],p[s]),sub(mul(W(s),r),mul(W(r),s)))//d
    return rays,edges
infty=10**30
def count_support(types,G,hmax):
    rays,edges=raygraph(types,G)
    n=len(rays); res=[infty]*(hmax+1)
    for i,ray in enumerate(rays):
        if ray[0]<=0 or ray[1]<0: continue
        S=[[infty]*(hmax+1) for _ in range(n+1)]
        S[0][0]=0
        for j in range(n):
            for d,cost in enumerate(S[j][:-1]):
                if cost==infty: continue
                for k in range(j+1,n+1):
                    edge=edges.get(((i+j)%n,(i+k)%n))
                    if edge is None: continue
                    S[k][d+1]=min(S[k][d+1],cost+edge)
        res=[min(a,b) for a,b in zip(res,S[-1])]
    return list(itertools.accumulate(res,min))
types=set(v for t in tabs61 for v in t)
Us=count_support(types,G,22)
assert Us[6:]==[3041664,3020928,3000192,2979456,2958720,2937984,2917248,2915448,2913648,2911848,2910048,2908248,2906448,2904648,2902848,2901048,2899248]
print('h=6..22',Us[6:])
ks=[k for k in range(23)]
def hlimit(k): return 22-max(0,k-6)
byU={}
for k in ks: byU.setdefault(Us[hlimit(k)], []).append(k)
filtered={}
for U,kk in byU.items():
    filtered.update(passfilter(tabs61,U,kk))
Js={}
counts={}
byk={}
for k,tb in filtered.items():
    if not all(tb): continue
    matches={}
    for vs in product(*(tuple(t) for t in tb)):
        if sum(v[1]==0 for v in vs)!=k: continue
        key=tuple(sorted(vs))
        z=sum(t[v] for t,v in zip(tb,vs))
        matches[key]=max(matches.get(key,z),z)
    if not matches: continue
    U=Us[hlimit(k)]
    kept={vs:z for vs,z in matches.items() if 9*sum(w(v) for v in vs)**2 + U*z>=599*72*U}
    print('k/multisets/ray-count survivors',k,len(matches),len(kept))
    counts[k]=(len(matches),len(kept))
    byk[k]=kept
    Js.update(kept)
print('candidates',len(Js))

assert counts=={9:(24,4),10:(96,23)}


def capbound(vs,G):
    counter=Counter(primitive(v) for v in vs)
    assert counter.pop((1,0))>=6
    types=sorted(counter)
    rays,E=raygraph([(1,0)]+types,G)
    at_end=rays.index((0,1))
    caps=tuple(counter[t] for t in types)
    local={}
    for r in range(at_end):
        for mids in itertools.combinations(range(1,at_end),r):
            counts=Counter(form(rays[i]) for i in mids)
            cnt=tuple(counts[t] for t in types)
            way=(0,)+mids+(at_end,)
            cost=sum(E[a,b] for a,b in zip(way,way[1:]))
            if all(c<=m for c,m in zip(cnt,caps)):
                local[cnt]=min(local.get(cnt,cost),cost)
    dp={(0,)*len(types):0}
    for _ in range(6):
        new={}
        for p,base in dp.items():
            for q,v in local.items():
                t=tuple(a+b for a,b in zip(p,q))
                if all(a<=b for a,b in zip(t,caps)):
                    total=base+v
                    new[t]=min(new.get(t,total),total)
        dp=new
    return min(dp.values())
def testcaps(G,Js):
    from fractions import Fraction
    W=weights(G); kept={}
    for vs,z in Js.items():
        U=capbound(vs,G)
        T=sum(W(v) for v in vs)
        bound=Fraction(T**2,8*U)+Fraction(z,72)
        if len(Js)==1:
            assert (U,T,z,bound)==(64464502,567356,-1836,Fraction(38592759041,64464502))
            print('final U,T,Z,bound',U,T,z,bound)
        if bound>=599: kept[vs]=z
    return kept
survive={}
for k,group in sorted(byk.items()):
    left=testcaps(G,group)
    print('k/type-capacity survivors',k,len(left))
    assert len(left)==int(k==10)
    survive.update(left)
assert len(survive)==1
last,=survive
print('type-capacity result',sorted(Counter(last).items()),survive[last])
assert Counter(last)==dict(zip(K,H)) and survive[last]==-1836
assert not testcaps(generators((0,10,20,22,25,15,13)),survive)


def independent_second(tabs):
    # Maximize the additive f value at each exact aggregate (L,Y).
    scores={(0,0):0}
    for tab in tabs:
        opts=[(x+y,y,2*z-18*y*(x-y)) for (x,y),z in tab.items()]
        old=scores; scores={}
        for (l,t),v in old.items():
            for delta,y,weight in opts:
                state=(l+delta,t+y)
                trial=v+weight
                scores[state]=max(scores.get(state,trial),trial)
    targets=[(l,y,f) for (l,y),f in sorted(scores.items())
             if 3*l*l-3*y*y+f>=144*598]
    print('final aggregate states and surviving (L,Y,f)',len(scores),targets)
    assert targets==[(178,33+j,-5562+186*j) for j in range(5)]
    def pair(x,u):
        return min(x[0]*u[1],x[1]*u[0])
    def bin_sum(n0,n1,b,c):
        local=[(4,2)]*n0+[(2,4)]*n1+[(3,3)]*b+[(5,5)]*c
        return sum(pair(x,y) for x,y in itertools.combinations(local,2))
    costs={}
    for a,b,c in product(range(10),range(5),range(4)):
        p=min(bin_sum(s,a-s,b,c) for s in range(a+1))
        assert p>=10*a+12*b+16*c-16 and p>=10*a+13*b+17*c-17
        costs[a,b,c]=p
    for j in range(5):
        assignment=[(1,0,1)]*3
        if j<4: assignment += [(2,0,0)]*(3-j)+[(1,1,0)]*j
        else: assignment += [(1,1,0)]*2+[(0,2,0)]
        assert tuple(map(sum,zip(*assignment)))==(9-j,j,3)
        target=max(42+2*j,39+3*j)
        assert sum(costs[t] for t in assignment)==target
        upper=3*178*178-5562+186*j-18*(4*(9-j)+9*j+75)-36*target
        assert upper<86112
        print('j, optimum relaxed pair cost, bound on 144*area',j,target,upper)
independent_second(tabs)


def actual_arcs(rows):
    from fractions import Fraction
    pieces=[{(a+j%5,b+j//5) for j in range(25) if (m>>j)&1} for a,b,m in rows]
    mid=[]
    for i,s in enumerate(pieces):
        hits=[(j,add(p,q)) for p in s for q in nbr(p) for j,t in enumerate(pieces) if i!=j and q in t]
        assert sorted(j for j,m in hits)==sorted(((i-1)%22,(i+1)%22))
        mid.append(next(m for j,m in hits if j==(i+1)%22))
    area2=sum(det(mid[i-1],mid[i]) for i in range(22))
    assert area2>0
    totalz=0; vs=[]; actual_types=[]
    for i,S in enumerate(pieces):
        nxt={}
        for p in S:
            for k,d in enumerate(D):
                if add(p,d) in S: continue
                A=add(mul(6,p),mul(2,add(d,D[(k+1)%6])))
                M=add(mul(6,p),mul(3,d))
                B=add(mul(6,p),mul(2,add(d,D[(k-1)%6])))
                nxt[A]=M; nxt[M]=B
        a,b=mul(3,mid[i-1]),mul(3,mid[i])
        u=a; z=det(b,a)
        while u!=b:
            v=nxt[u]; z+=det(u,v); u=v
        totalz+=z
        v=sub(mid[i],mid[i-1]); vs.append(v); actual_types.append(form(v))
    val=Fraction(area2,8)+Fraction(totalz,72)
    assert val==597
    print('physical contact cycle/shoelace and arc correction',area2,totalz,val)
    print('witness L,Y and edge types',sum(sum(v) for v in actual_types), sum(y for x,y in actual_types), sorted(Counter(actual_types).items()))
actual_arcs(data)


def check_supplied(source):
    """Run the two original attempt-2 blocks and compare every arc-table entry."""
    import hashlib
    import re

    assert hashlib.sha256(source.encode()).hexdigest() == "85952dd9e0c0dcc803ebff8f15b03e2630fb19d62f85adcaa9f668b39d5e714e"
    blocks = re.findall(r"```python\n(.*?)\n```", source, re.S)
    assert len(blocks) == 2
    context = {}
    exec(compile("\n\n".join(blocks), "original-attempt2-blocks", "exec"), context)
    assert all(context["options"](s) == t for s,t in zip(shapes,tabs))
    print("Original certificate passed; all 500 entries match the independent enumeration.")

def check_lean_rows(source):
    """Compare the concrete Lean rows with fresh geometric enumeration in canonical shape order."""
    import re

    rows = re.findall(r"⟨-?\d+,-?\d+,-?\d+,\d+,\d+,#\[([^\]]*)\]⟩", source)
    triples = [re.findall(r"⟨(-?\d+),(-?\d+),(-?\d+)⟩", row) for row in rows]
    from_lean = [{(int(x), int(y)): int(z) for x,y,z in row} for row in triples]
    assert from_lean == tabs
    print("All 22 Lean rows, including all 500 entries, match the independent geometric tables.")

if __name__ == "__main__":
    from pathlib import Path

    directory = Path(__file__).resolve().parent
    lean = directory / "Pentahex597.lean"
    supplied = directory / "1003-attempt2.md"
    if lean.is_file():
        check_lean_rows(lean.read_text(encoding="utf-8"))
    if supplied.is_file():
        check_supplied(supplied.read_text(encoding="utf-8"))
