"""Independent checks of the example and arbitrary signed coefficients. Uses Python's standard library."""
from itertools import permutations
from math import prod
from random import Random

def det(matrix):
    """Fraction-free elimination with exact pivoting."""
    a = [row[:] for row in matrix]
    n = len(a)
    if n == 0:
        return 1
    previous, sign = 1, 1
    for i in range(n-1):
        if a[i][i] == 0:
            j = next((j for j in range(i+1,n) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for r in range(i+1,n):
            for s in range(i+1,n):
                numer = a[r][s]*pivot - a[r][i]*a[i][s]
                assert numer % previous == 0
                a[r][s] = numer // previous
        previous = pivot
    return sign*a[-1][-1]

def matrices(a,b):
    k=len(a)
    c=[[a[i] if i==j else 1 if j==i+1 else b[j] if i==j+1 else 0 for j in range(k)] for i in range(k)]
    f=[[int((i,j) in ((0,k-1),(k-1,0))) for j in range(k)] for i in range(k)]
    h=[f[i]+c[i] for i in range(k)]+[[c[j][i] for j in range(k)]+[b[-1]*v for v in f[i]] for i in range(k)]
    return c,h,[r[k:]+r[:k] for r in h]

def check():
    c,h,m = matrices([3,3],[2,2])
    groups=[[],[],[]]
    for cols in permutations(range(4)):
        v=prod(m[r][col] for r,col in enumerate(cols))
        s=sum(x>y for i,x in enumerate(cols) for y in cols[i+1:])
        if v:
            n=sum(x>=2 for x in cols[:2])
            assert n==sum(x<2 for x in cols[2:])
            groups[n].append((-1)**s*v)
    assert list(map(sum,groups))==[49,-44,4]
    assert sorted(groups[1])==[-18,-18,-4,-4]
    assert det(c)==7 and det(h)==9 and det(m)==9
    rng=Random(512)
    for k in range(2,11):
        for _ in range(15):
            a,b=[[rng.choice(range(-3,5)) for i in range(k)] for _ in range(2)]
            c,h,m=matrices(a,b)
            x,y,v,w=1,0,0,1
            for ai,bi in zip(a,b):
                x,y,v,w=x*ai+y,-x*bi,v*ai+w,-v*bi
            assert (-1)**k*det(h)==det(m)==(x+w)**2-4*prod(b)
    print('Example groups:',groups,'; determinant 9. Passed 135 signed-coefficient checks for k=2..10.')

if __name__=="__main__":
    check()
