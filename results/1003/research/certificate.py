"""Integer certificate from Open Math 1003. Python standard library."""
from collections import Counter
from functools import cache
from itertools import product
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
ROWS=[
 (-2,-2,0x1843),(-4,-5,0x1c42),(-5,-8,0x1c44),(-4,-11,0xc46),
 (-3,-16,0x108444),(0,-21,0x108888),(4,-25,0x884c),(8,-28,0xc4c),
 (12,-31,0x5c2),(16,-31,0x8e4),(19,-31,0x1e8),(23,-30,0x10c3),
 (25,-27,0x865),(25,-24,0xc86),(26,-21,0x8461),(25,-17,0x8846),
 (22,-13,0x19084),(18,-9,0x19108),(13,-5,0x9910),(9,-1,0xec),
 (4,0,0x1f),(1,0,0x67)]
V=((2,2),(-2,4),(-4,2),(-2,-2),(2,-4),(4,-2))
def nbr(p):
    x,y=p
    return [(x+a,y+b) for a,b in D]
def norm(s):
    a,b=min(s)
    return tuple(sorted((x-a,y-b) for x,y in s))
def orbit(s):
    out=set()
    for _ in range(6):
        out.add(norm(s));out.add(norm([(y,x) for x,y in s]))
        s=[(-y,x+y) for x,y in s]
    return out
def components(s):
    left=set(s)
    while left:
        p=left.pop();block={p};stack=[p]
        while stack:
            for q in nbr(stack.pop()):
                if q in left:
                    left.remove(q);block.add(q);stack.append(q)
        yield block
def placement():
    pieces=[{(a+j%5,b+j//5) for j in range(25) if m>>j&1} for a,b,m in ROWS]
    fence=set.union(*pieces)
    box=set(product(range(-6,29), range(-32,3)))
    outside,hole=sorted(components(box-fence),key=lambda c:(-6,-32) not in c)
    return pieces,fence,box,outside,hole
def det(p,q):
    return p[0]*q[1]-p[1]*q[0]
def typ(x,y):
    for _ in range(6):
        if x>=0 and y>=0:return max(x,y),min(x,y)
        x,y=-y,x+y
    raise AssertionError
def options(shape):
    best={(0,0):0}
    for s in orbit(shape):
        edges=set()
        for x,y in s:
            verts=[(6*x+a,6*y+b) for a,b in V]
            edges.update((v,verts[i-1]) for i,v in enumerate(verts))
        bd={e for e in edges if e[::-1] not in edges};nxt=dict(bd)
        assert len(nxt)==len(bd)==len(set(nxt.values()))
        p=start=min(nxt);poly=[]
        while True:
            q=nxt[p];poly.extend((p,((q[0]+p[0])//2,(q[1]+p[1])//2)));p=q
            if p==start:break
        assert len(poly)==2*len(bd)
        assert sum(det(p,poly[(i+1)%len(poly)]) for i,p in enumerate(poly))==-360
        for i in range(1,len(poly),2):
            a=p=poly[i];z=0
            for d in range(1,len(poly)):
                q=poly[(i+d)%len(poly)];z+=det(p,q);p=q
                if d%2==0:
                    x,y=q[0]-a[0],q[1]-a[1]
                    assert x%3==y%3==0
                    v=typ(x//3,y//3);best[v]=max(best.get(v,-10**9),z+det(q,a))
    return best
def T(n):return n*(n-1)//2
def one(a,b,c):
    return 4*T(a)+4*(T(a//2)+T(a-a//2))+6*a*b+10*a*c+9*T(b)+15*b*c+25*T(c)
@cache
def bins(k,a,b,c):
    if k==1:return one(a,b,c)
    return min(one(r,s,t)+bins(k-1,a-r,b-s,c-t) for r in range(a+1)
               for s in range(b+1) for t in range(c+1))
def check():
    fixed={((0,0),)}
    for _ in range(4):
        fixed={norm((*s,p)) for s in fixed for a in s for p in nbr(a) if p not in s}
    classes={min(orbit(s)) for s in fixed}
    P,F,box,outside,hole=placement()
    assert len(P)==len(classes)==22 and {min(orbit(s)) for s in P}==classes
    assert all(len(s)==5 and len(list(components(s)))==1 for s in P)
    assert len(F)==110 and len(list(components(F)))==1
    assert all(-6<x<28 and -32<y<2 for x,y in F)
    assert (len(box),len(outside),len(hole))==(1225,518,597)
    tabs=[options(s) for s in sorted(classes)]
    assert sum(map(len,tabs))==500
    def weight(x,y,z):return 2*z-18*y*(x-y)-198*y
    lengths=[];tops=[];caps=[];choices=Counter()
    for tab in tabs:
        m=max(x+y for x,y in tab)
        q=max(weight(x,y,z) for (x,y),z in tab.items() if x+y==m)
        u=max(531*(x+y)+weight(x,y,z) for (x,y),z in tab.items())
        near=tuple(sorted((y,q-weight(x,y,z)) for (x,y),z in tab.items()
                          if x+y==m and q-weight(x,y,z)<=111))
        lengths.append(m);tops.append(q);caps.append(u);choices[near]+=1
    assert Counter(lengths)=={6:5,8:11,10:6} and sum(tops)==-12096 and sum(caps)==82422
    assert choices=={((0,0),):10,((5,0),):3,((2,0),(3,12)):9}
    out=[]
    for j in range(5):
        a,b,c=9-j,j,3
        cost=bins(6,a,b,c)
        v=3*178**2-5562+186*j-18*(4*a+9*b+25*c)-36*cost
        assert v<144*598
        out.append((j,cost,v))
    assert [q[2] for q in out]==[85980,86004,86028,86052,86040]
    return {"free_pieces":22,"occupied":110,"outside":518,"hole":597,"arc_options":500,
            "short_bound":3267+sum(caps),"cases":out,"threshold":144*598}
if __name__=="__main__":
    import json
    print(json.dumps(check(),indent=2))
