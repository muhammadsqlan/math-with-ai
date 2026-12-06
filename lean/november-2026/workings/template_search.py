"""Enumerate cyclic bye-gap compositions and search distinct edge lengths."""
from itertools import permutations, combinations
from pathlib import Path
from random import Random
from sys import argv
import json
from search_graphs import pair_slots


def compositions(total,parts):
    if parts==1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in compositions(total-i,parts-1):
                yield (i,)+tail


def run(q,r,g,maxwork):
    n=2*g*q+1
    inv=pow(q,-1,r)
    rng=Random(71)
    candidates=0
    for perm in permutations(range(1,r)):
        order=(0,)+perm+(0,)
        least=[((b-a-1)*inv)%r for a,b in zip(order,order[1:])]
        for extra in compositions((2*g*r-sum(least))//r,r):
            a=tuple(x+r*y for x,y in zip(least,extra))
            if max(a)!=a[0] or any(a[i:]+a[:i]>a for i in range(1,r)):
                continue
            slots=[[] for _ in range(r)]
            bye=0
            for length in a:
                for k in range(1,length+1):
                    color=bye+q*k
                    slots[color%r].append((-(color//r))%n)
                bye+=1+q*length
            ds={min(abs(x-y),n-abs(x-y)) for vs in slots for x,y in combinations(vs,2)}
            if len(ds)<r*g: continue
            candidates+=1
            found=pair_slots(slots,n,rng,maxwork)
            if found:
                return dict(q=q,r=r,g=g,base=found,gaps=a),candidates
    return None,candidates


if __name__=='__main__':
    q,r,g0,g1,budget=map(int,argv[1:])
    for g in range(g0,g1+1):
        rec,k=run(q,r,g,budget)
        print(q,r,g,k,bool(rec),flush=True)
        if rec:
            with Path(__file__).with_name(f'template_{q}_{r}_{g}.json').open('x') as f: json.dump(rec,f)
            break
