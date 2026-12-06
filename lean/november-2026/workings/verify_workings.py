"""Independent direct checks of explicit graph and poset witnesses, and proof replay."""
import argparse
import math
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tail_search import check
from wild import bad_colors


def circular(q):
    n=2*q+1
    p=n*(q-1)
    edges=[(2*i%n,(2*i+1)%n) for i in range(p)]
    assert len({tuple(sorted(e)) for e in edges})==n
    assert math.gcd(p,q)==1
    assert (2*(q-1)*2+1)*q < 2*p < 2*(2*(q-1)+1)*q
    for i in range(p):
        assert len({v for j in range(q) for v in edges[(i+j)%p]})==2*q


def tails(d):
    return [[-1,0,3],[1,4,6],[5,7,8]] if d==0 else [[-1,0,1,*range(3,3+d)]]


def cyclic_partition(n):
    if n==3: return [[0,1,2]]
    m,d=divmod(n,3)
    tail=tails(d)
    k=m-len(tail)
    prefix=[[3*i,3*i+1,3*i+5] for i in range(k)]
    return prefix+[[2 if x==-1 else 3*k+x for x in part] for part in tail]


def witness_balance(exts):
    # Build the graph directly from the published Hasse diagram, and enumerate
    # complete compatible orders. No call to the order-ideal counting routine.
    n=14+len(exts)
    successors=[set() for _ in range(n)]
    for i in range(12):
        successors[i].add(i+2)
    for i in (0,2,3,4,5,6,7,8,10):
        successors[i].add(i+3)
    for z,(lo,hi) in enumerate(exts,14):
        for u in range(z):
            if lo>>u&1:successors[u].add(z)
            if hi>>u&1:successors[z].add(u)
    pred=[{i for i in range(n) if j in successors[i]} for j in range(n)]
    counts=[[0]*n for _ in range(n)]
    done=set()
    current=[]
    def visit():
        if len(done)==n:
            for j,v in enumerate(current):
                for u in current[:j]:counts[u][v]+=1
            return 1
        total=0
        for v in range(n):
            if v in done or not pred[v]<=done:continue
            done.add(v); current.append(v)
            total+=visit()
            current.pop();done.remove(v)
        return total
    total=visit()
    best=max(min(counts[x][y],counts[y][x]) for x,y in combinations(range(n),2))
    return total,Fraction(best,total)


def six_window_check(p):
    # Independently count complete cyclic witnesses for g=1 on 13 vertices.
    # Track the unavailable vertices from the previous five edges explicitly.
    q=6;n=13
    edges=[3<<(2*i) for i in range(q)]
    used=set(edges)
    def visit():
        k=len(edges)
        if k==p:
            for s in range(p-q+1,p):
                vertices=0
                for j in range(q):
                    vertices|=edges[(s+j)%p]
                if vertices.bit_count()!=2*q: return 0
            return 1
        forbidden=0
        for e in edges[-q+1:]:forbidden|=e
        free=[v for v in range(n) if not forbidden>>v&1]
        total=0
        for a,b in combinations(free,2):
            e=(1<<a)|(1<<b)
            if e in used:continue
            old=edges[k-q]
            if k<2*q and not (e&(old&-old)):continue
            if any(e&f for f in edges[:max(0,k+q-p)]):continue
            used.add(e);edges.append(e)
            total+=visit()
            edges.pop();used.remove(e)
        return total
    return visit()


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    for q in range(3,65): circular(q)
    print('Multigraph colorings verified through denominator 64.',flush=True)
    for d in (0,1,2):
        row=check(tails(d),d,True)
        assert row[-1]==0
        print('Reflection automaton, remainder',d,row,flush=True)
    for n in range(3,502,2):
        parts=cyclic_partition(n)
        assert len(parts)==n//3 and not bad_colors(parts)
    print('Direct connectivity: all odd orders from 3 to 501.',flush=True)
    for ex,expected in [
        ([],(725,Fraction(254,725))),
        ([(1,16352)],(3186,Fraction(1219,3186))),
        ([(11,16320),(31,16000)],(6129,Fraction(10,27))),
        ([(11,16128),(63,13312)],(17533,Fraction(6713,17533)))]:
        assert witness_balance(ex)==expected
    print('Direct enumeration agrees on all four poset witnesses.',flush=True)
    for p in (65,71,77):
        assert six_window_check(p)==0
    print('Second implementation excludes all three q=6 density-tight orderings on 13 vertices.',flush=True)
    if args.full:
        folder=Path(__file__).resolve().parent
        for script in ['check_links.py','nine_points.py','poset.py','two_points.py']:
            subprocess.run([sys.executable,'-B',str(folder/script)],check=True)
