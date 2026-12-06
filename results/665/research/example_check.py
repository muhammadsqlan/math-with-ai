"""Exact, independent checks on both numerical examples. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod

@lru_cache(None)
def full_binary(forks):
    if forks==0:return ((),)
    return tuple((left,right) for i in range(forks)
                 for left,right in product(full_binary(i),full_binary(forks-1-i)))

def fringes(t):
    yield t
    for child in t:yield from fringes(child)

def stats(t):
    return Counter(map(len,fringes(t)))

def count(q,t):
    return sum(s==q for s in fringes(t))

def weight(t):
    return prod(F(1,2) for _ in fringes(t))

def limit_cov(t,s):
    dt,ds=stats(t),stats(s)
    et=sum(dt.values())-1;es=sum(ds.values())-1
    correction=et*es-sum(dt[d]*ds[d]/F(1,2) for d in set(dt)|set(ds))
    return weight(s)*count(t,s)+weight(t)*(count(s,t)-(s==t))+weight(t)*weight(s)*correction

def verify():
    leaf=(); c=(leaf,leaf); w=(c,leaf); mirror=(leaf,c)
    gallery=((c,c),(w,leaf),(mirror,leaf),(leaf,w),(leaf,mirror))
    assert len(gallery)==len(set(gallery))==5 and set(gallery)==set(full_binary(3))
    assert all(stats(t)==Counter({0:4,2:3}) for t in gallery)
    X=[count(c,t) for t in gallery];Y=[count(w,t) for t in gallery]
    Z=[x-y for x,y in zip(X,Y)]
    assert X==[2,1,1,1,1] and Y==[0,1,0,1,0] and Z==[2,0,1,0,1]
    avg=lambda values:F(sum(values),5)
    mean=avg(Z);mean_sq=avg([z*z for z in Z]);vz=mean_sq-mean*mean
    covxy=avg([x*y for x,y in zip(X,Y)])-avg(X)*avg(Y)
    assert (mean,mean_sq,vz,covxy)==(F(4,5),F(6,5),F(14,25),F(-2,25))
    gxx,gxy,gyy=(limit_cov(c,c),limit_cov(c,w),limit_cov(w,w))
    assert (gxx,gxy,gyy)==(F(1,32),0,F(11,512))
    assert limit_cov(w,c)==gxy and gxx+gyy-2*gxy==F(27,512)
    return dict(X=X,Y=Y,Z=Z,mean=str(mean),mean_square=str(mean_sq),
                seven_vertex_variance=str(vz),seven_vertex_covariance=str(covxy),
                limiting_covariance=[[str(gxx),str(gxy)],[str(gxy),str(gyy)]],
                limiting_score_variance_per_vertex=str(gxx+gyy-2*gxy))
if __name__=="__main__":
    import json
    print(json.dumps(verify(),indent=2))
