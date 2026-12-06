"""Replay the reviewed finite certificate for t = 493/350. Python standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json

t = F(493,350)
a = F(4820,6713)
s = F(241000,472787)
A = 493**2+350**2
B = (493*350)**2
Ad = -2*A
Bd = (493**2-350**2)**2
WITNESSES = [(281,F(5,16),F(1,16),F(241,3944)),
             (1,F(14103111,6748000),F(15634361,6748000),F(17007161,9505040))]
DATA = [(19,24,(6,12),(1,0,1,0)), (37,48,(3,8),(0,0,1,0)),
        (41,48,(32,9),(1,1,2,0)), (89,96,(67,64),(0,1,1,2))]

def root(q):
    q=F(q)
    assert q>=0
    x,y=isqrt(q.numerator),isqrt(q.denominator)
    assert x*x==q.numerator and y*y==q.denominator
    return F(x,y)

def products(primes):
    out=[1]
    for p in primes:
        out += [p*z for z in out]
    return sorted(out)

def quartic(d,m,n,k,h):
    return d*m**4+k*m*m*n*n+(h//d)*n**4

def survives(d,mod,k,h):
    squares={x*x%mod for x in range(mod)}
    return any(quartic(d,m,n,k,h)%mod in squares for x in range(mod) for m,n in ((x,1),(1,x)))

def mod(q,p):
    return q.numerator*pow(q.denominator,-1,p)%p

def add(P,Q,b,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and (y+v)%p==0: return None
    if x==u:
        k=(3*x*x+2*(1+b*b)*x+b*b)*pow(2*y,-1,p)%p
    else:
        k=(v-y)*pow(u-x,-1,p)%p
    w=(k*k-1-b*b-u-x)%p
    return w,(k*(x-w)-y)%p

def mul(n,P,b,p):
    R=None
    for _ in range(n):
        R=add(R,P,b,p)
    return R

def rank3(matrix):
    M=[list(r) for r in matrix]
    for i in range(4):
        j=next(j for j in range(i,4) if M[j][i])
        M[j],M[i]=M[i],M[j]
        v=pow(M[i][i],-1,3)
        M[i]=[x*v%3 for x in M[i]]
        for j in range(4):
            if j!=i:
                k=M[j][i]
                M[j]=[(x-k*y)%3 for x,y in zip(M[j],M[i])]
    return M

def check():
    assert a/s==t and 3*11*13*281==493**2-350**2
    assert all(1+z*z==d*r*r and 1+(z/t)**2==d*h*h for d,z,r,h in WITNESSES)
    ds=products([3,11,13,281])
    d64=[d for d in ds if survives(d,64,Ad,Bd)]
    d9=[d for d in d64 if survives(d,9,Ad,Bd)]
    assert d64==[1,33,281,9273] and d9==[1,281]
    for m in range(9):
        for n in range(9):
            if m%3 or n%3:
                f=quartic(33,m,n,Ad,Bd)
                assert (f%3==2 if m%3 and n%3 else f%9==6)
    ds0=products([2,5,7,17,29])
    original=[d for d in ds0+[-x for x in ds0] if survives(d,13,A,B)]
    assert len(original)==32
    seeds=[F(4820,6713),F(5,16),F(16,5)]
    points=[(z*z,z*root((z*z+1)*(z*z+t*t))) for z in seeds]
    points += [(F(-4901,2500),F(2639,12500))]
    assert all(y*y==x*(x+1)*(x+t*t) for x,y in points)
    for p,N,G,row in DATA:
        b=mod(t,p)
        assert b*(b*b-1)%p and N==1+sum((y*y-x*(x+1)*(x+b*b))%p==0 for x in range(p) for y in range(p))
        for P,c in zip(points,row):
            R=tuple(mod(x,p) for x in P)
            assert mul(N//3,R,b,p)==mul(c,G,b,p)
        assert mul(3,G,b,p) is None
    assert rank3([r[-1] for r in DATA])==[[int(i==j) for j in range(4)] for i in range(4)]
    sextuple=list(map(F,["4820/6713","-6713/4820","-12404587884/9588301885","3431235/6471332","283285860/1002165649","-9747036/8089165"]))
    assert len(set(sextuple))==6 and all(sextuple)
    assert len([root(1+x*y) for x,y in combinations(sextuple,2)])==15
    return dict(classes=d9,after_64=d64,original_descent_upper=32,dual_descent_upper=2,
                rank_lower=4,rank_upper=4,finite_field_orders=[x[1] for x in DATA],sextuple_edges=15)
if __name__=="__main__":
    print(json.dumps(check(),indent=2))
