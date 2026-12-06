"""The data behind the diagrams, derived from the cycle convention in the paper."""
from collections import Counter
from itertools import combinations, permutations

def cycles(word):
    visited=set()
    result=[]
    for first in range(len(word),0,-1):
        if first in visited:
            continue
        block=[]
        x=first
        while x not in visited:
            block.append(x)
            visited.add(x)
            x=word[x-1]
        result.append(tuple(block))
    return result[::-1]

def theta(p):
    return tuple(x for block in cycles(p) for x in block)

def orbit(p):
    out=[p]
    q=theta(p)
    while q!=p:
        assert q not in out
        out.append(q)
        q=theta(q)
    return out

def increasing(p):
    return [tr for tr in combinations(range(len(p)),3) if p[tr[0]]<p[tr[1]]<p[tr[2]]]

def census(n):
    seen=set()
    loops=[]
    for p in permutations(range(1,n+1)):
        if p not in seen:
            lap=orbit(p)
            assert not any(q in seen for q in lap)
            loops.append(lap)
            seen.update(lap)
    return loops

tiny=orbit((2,3,1))
short=orbit((3,2,1,6,5,4))
long=orbit((2,6,5,1,4,3))
six=census(6)
keepers=Counter(len(lap) for lap in six for p in lap if not increasing(p))
assert len(tiny)==3 and len(short)==3 and len(long)==12
assert [i for i,p in enumerate(long) if not increasing(p)]==[0,1,3,7]
assert sum(map(len,six))==720 and sum(keepers.values())==132
assert [sum(v for d,v in keepers.items() if k%d==0) for k in (1,4,3,12)]==[0,0,1,5]

def digits(p):
    return "".join(map(str,p))
