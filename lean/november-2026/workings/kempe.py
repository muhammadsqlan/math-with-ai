"""Preserve every color window and degree while eliminating repeated edges."""
import math
import random
import sys
import json
from collections import Counter
from pathlib import Path


def construct(q,r,g,seed,steps):
    rng=random.Random(seed)
    n=2*g*q+1
    p=n*r
    edges=[]
    occ=[{} for _ in range(n)]
    def edge(a,b): return (a,b) if a<b else (b,a)
    for c in range(p):
        vs=[(2*g*c+i)%n for i in range(2*g)]
        rng.shuffle(vs)
        for a,b in zip(vs[::2],vs[1::2]):
            idx=len(edges)
            occ[a][c]=idx
            occ[b][c]=idx
            edges.append(edge(a,b))
    count=Counter(edges)
    score=len(edges)-len(count)
    best=score
    for it in range(steps):
        old={}
        if g>1 and rng.random()<0.28:
            c=rng.randrange(p)
            a,b=rng.sample(range(c*g,(c+1)*g),2)
            s,t=edges[a]
            u,v=edges[b]
            if rng.randrange(2): u,v=v,u
            old[a]=edge(s,u)
            old[b]=edge(t,v)
        else:
            x,y=rng.sample(range(n),2)
            # Connected components of equal-label conflicts are alternating runs.
            # Each occurrence is represented separately, even at equal colors.
            both=sorted([(c,0) for c in occ[x]]+[(c,1) for c in occ[y]])
            cuts=[i for i,(c,k) in enumerate(both)
                  if (c-both[i-1][0])%p>=q]
            if len(cuts)<2: continue
            a=rng.randrange(len(cuts))
            i,j=cuts[a],cuts[(a+1)%len(cuts)]
            comp=both[i:j] if i<j else both[i:]+both[:j]
            if 2*sum(k for _,k in comp)!=len(comp): continue
            for c,k in comp:
                v=y if k else x
                other=x if k else y
                h=occ[v][c]
                a,b=edges[h]
                if (a,b)==edge(x,y): continue
                old[h]=edge(other,b if a==v else a)
        if not old: continue
        delta=Counter(old.values())
        delta.subtract(edges[h] for h in old)
        diff=sum((count[e]>0)-(count[e]+d>0) for e,d in delta.items())
        temp=0.09+0.75*(1-(it%20000)/20000)**2
        if diff>0 and rng.random()>=math.exp(-diff/temp): continue
        for h in old:
            a,b=edges[h]
            del occ[a][h//g],occ[b][h//g]
        for h,(a,b) in old.items():
            edges[h]=(a,b)
            occ[a][h//g]=occ[b][h//g]=h
        count.update(delta)
        score+=diff
        best=min(best,score)
        if score==0:
            return {'q':q,'g':g,'r':r,'colors':[edges[g*c:g*c+g] for c in range(p)]},best
    return None,best


if __name__=='__main__':
    q,r,g,steps,rep=map(int,sys.argv[1:6])
    for seed in range(rep):
        rec,best=construct(q,r,g,seed,steps)
        print((q,r,g,seed),best,flush=True)
        if rec:
            name=Path(__file__).with_name(f'simple_{q}_{r}_{g}_{seed}.json')
            with name.open('x') as f: json.dump(rec,f,separators=(',',':'))
            break
