import os
if hasattr(os, 'sched_getaffinity'):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
if hasattr(os, 'nice'):
    os.nice(max(0, 15-os.nice(0)))
from itertools import permutations
def stack_pass(p):
    stack, out = [], []
    for x in p:
        while stack and stack[-1] < x:
            out.append(stack.pop())
        stack.append(x)
    return tuple(out + stack[::-1])
e = [[1]]
def E(n,k):
    return e[n][k] if 0 <= k < len(e[n]) else 0
for n in range(1, 101):
    e.append([(k+1)*E(n-1,k)+(n-k)*E(n-1,k-1) for k in range(n)])
for n in range(4,101):
    w=[]
    for k in range(n):
        d2=5*E(n-2,k-1)+(2*n-3)*(E(n-3,k-1)+E(n-3,k-2))
        assert d2%2==0
        w.append(E(n,k)-d2//2)
        if n>=8 and 1<=k<=n-2:
            assert (k+1)*(n-k)*d2<=n*E(n,k)
    assert all(w[k]**2>w[k-1]*w[k+1] for k in range(1,n-1))
    if n<=9:
        expected=tuple(range(1,n+1))
        actual=[0]*n
        for p in permutations(expected):
            q=p
            for _ in range(n-3):
                q=stack_pass(q)
            if q==expected:
                actual[sum(x>y for x,y in zip(p,p[1:]))]+=1
        assert w==actual
        print(n,actual,sum(actual),min(w[k]**2-w[k-1]*w[k+1] for k in range(1,n-1)),flush=True)
print('Verified through n=100 by recurrence, through n=9 by independent enumeration.')
