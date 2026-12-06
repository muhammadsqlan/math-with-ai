"""Independent arithmetic checks for the drawn examples. No extremal search."""
from fractions import Fraction as F
from itertools import combinations
from math import comb

def bits(x):
    return x.bit_count() % 2

def edge(a,b):
    return tuple(sorted((a,b)))

def projection(d, edges, ij, endpoints):
    i,j=ij
    outside=[u for u in range(d) if u not in ij]
    table=[]
    for z in range(1<<(d-2)):
        base=sum(((z>>n)&1)<<u for n,u in enumerate(outside))
        corners=[base,base^(1<<i),base^(1<<j),base^(1<<i)^(1<<j)]
        score=sum(edge(v,v^(1<<i)) in edges and edge(v,v^(1<<j)) in edges
                  for v in corners if bits(v)!=endpoints)
        assert score in (0,1)
        table.append(score)
    return table

def delta_and_spectrum(table):
    D=len(table).bit_length()-1
    if D<2:return
    pairs=list(combinations(range(D),2))
    true_delta=F(sum(table[z]!=table[z^(1<<a)^(1<<b)] for z in range(len(table)) for a,b in pairs),len(table)*len(pairs))
    spectral=F(0)
    for S in range(len(table)):
        coef=F(sum(value*(-1)**bits(S&z) for z,value in enumerate(table)),len(table))
        r=S.bit_count()
        spectral+=8*F(r*(D-r),D*(D-1))*coef*coef
    assert true_delta==spectral
    return true_delta

def audit(d,E):
    odd=[y for y in range(1<<d) if bits(y)]
    pairs=list(combinations(range(d),2))
    for endpoints in (0,1):
        tabs=[projection(d,E,ij,endpoints) for ij in pairs]
        mean=sum(F(sum(row),len(row)) for row in tabs)/len(pairs)
        centers=odd if endpoints==0 else [y^1 for y in odd]
        degrees=[sum(edge(y,y^(1<<i)) in E for i in range(d)) for y in centers]
        m=F(sum(degrees),len(degrees))
        v=sum((r-m)**2 for r in degrees)/len(degrees)
        assert mean==(m*(m-1)+v)/len(pairs)
        for row in tabs:delta_and_spectrum(row)
    return True

if __name__=="__main__":
    star={edge(1,z) for z in (0,3,5)}
    assert projection(3,star,(0,1),0)==[1,0]
    assert projection(3,star,(0,1),1)==[0,0]
    assert audit(3,star)
    walk={edge(0,1),edge(1,3)}
    tab=projection(4,walk,(0,1),0)
    assert tab==[1,0,0,0] and delta_and_spectrum(tab)==F(1,2)
    assert audit(4,walk)
    for d in range(2,8):
        layers={edge(x,x^(1<<i)) for x in range(1<<d) for i in range(d) if not (x>>i)&1 and not bits(x)}
        assert len(layers)==d*(1<<(d-2))
        assert audit(d,layers)
        if d>=4:
            assert all(delta_and_spectrum(projection(d,layers,ij,p))==0
                       for ij in combinations(range(d),2) for p in (0,1))
    assert F(31,4)*99==F(76725,100)
    assert 2*F(55,100)**2==F(605,1000)
    print("Q3 routes, Q4 two-bit test, degree/variance identity, Walsh identity, numerical illustration and half-density boundary all verified.")
