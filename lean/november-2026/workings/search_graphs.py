"""Search cyclic schedules of byes, then pair the active vertices by difference."""
import argparse
import collections
import itertools
import json
import math
import random
from pathlib import Path


def schedule(q, r, g, rng):
    n = 2*g*q + 1
    p = r*n
    residues = list(range(1, r))
    rng.shuffle(residues)
    residues = [0] + residues + [0]
    inverse = pow(q, -1, r)
    counts = [(inverse*(b-a-1)) % r for a, b in zip(residues, residues[1:])]
    extra, rem = divmod(2*g*r-sum(counts), r)
    if extra < 0 or rem:
        return None
    for _ in range(extra):
        counts[rng.randrange(r)] += r
    slots = [[] for _ in range(r)]
    bye = 0
    for m in counts:
        for j in range(1, m+1):
            color = bye+j*q
            phase = color % r
            slots[phase].append(((phase-color)//r) % n)
        bye += 1+m*q
    assert bye == p and all(len(set(s)) == 2*g for s in slots)
    return slots


def pair_slots(slots, n, rng, budget):
    def dist(a,b):
        d = abs(a-b)
        return min(d,n-d)
    options = {}
    for i, s in enumerate(slots):
        keys = [(i,v) for v in s]
        for x in keys:
            options[x] = [(y,dist(x[1],y[1])) for y in keys if y!=x]
            rng.shuffle(options[x])
    if len({d for opts in options.values() for _,d in opts}) < sum(map(len,slots))//2:
        return
    left = set(options)
    used = set()
    picked = []
    visits=0
    def dfs():
        nonlocal visits
        visits += 1
        if not left: return True
        if visits>=budget: return False
        best=None
        for x in sorted(left):
            opts = [(y,d) for y,d in options[x] if y in left and d not in used]
            if not opts: return False
            if best is None or len(opts)<len(best[1]):
                best = (x,opts)
        x,opts=best
        left.remove(x)
        for y,d in opts:
            left.remove(y)
            used.add(d)
            picked.append((x[0],x[1],y[1]))
            if dfs(): return True
            picked.pop()
            used.remove(d)
            left.add(y)
            if visits>=budget: break
        left.add(x)
        return False
    if dfs(): return [[[a,b] for s,a,b in picked if s==i] for i in range(len(slots))]


def find(q, trials, rng):
    rs=[r for r in range(q//2+1,q) if math.gcd(q,r)==1]
    for t in range(trials):
        r=rs[t%len(rs)]
        g=rng.randint(max(2,r//2),max(5,r+2))
        slots=schedule(q,r,g,rng)
        if slots is None: continue
        base=pair_slots(slots,2*g*q+1,rng,300)
        if base: return dict(q=q,r=r,g=g,base=base,trial=t+1)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('qs',type=int,nargs='+')
    ap.add_argument('--trials',type=int,default=500)
    ap.add_argument('--save',type=Path)
    args=ap.parse_args()
    for q in args.qs:
        rec=find(q,args.trials,random.Random(2100+q))
        if rec and args.save:
            with (args.save / f'graph_q{q}.json').open('x') as f:
                json.dump(rec,f)
        print(q, (rec and (rec['r'],rec['g'],rec['trial'])),flush=True)
