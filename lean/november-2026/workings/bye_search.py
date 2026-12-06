"""Optimize cyclic hole schedules and matchings; the output checker tests the graph itself."""
import math, random, sys
from collections import Counter
from pathlib import Path
import json


def run(q,r,g,seed,steps):
    rng=random.Random(seed)
    n=2*q*g+1;p=n*r
    holes=[list(range(x,p,n)) for x in range(n)]
    owner=[t%n for t in range(p)]
    def colors(h):
        return {s%p for i,a in enumerate(h) for s in range(a+q,
                h[i+1] if i+1<len(h) else h[0]+p,q)}
    active=[colors(h) for h in holes]
    rows=[[] for _ in range(p)]
    for x,cs in enumerate(active):
        for c in cs:rows[c].append(x)
    for row in rows:rng.shuffle(row)
    def key(a,b):return min(a,b)*n+max(a,b)
    counts=Counter(key(row[i],row[i+1]) for row in rows for i in range(0,2*g,2))
    score=g*p-len(counts);best=score
    def valid(h):
        return all(((h[(i+1)%r]-v)%p)%q==1 for i,v in enumerate(h))
    for step in range(steps):
        replace={}
        meta=None
        if rng.random()<0.6 or g==1:
            i=rng.randrange(p)
            # Local proposals can cross a lap boundary.
            j=(i+q*rng.choice([-1,1])*rng.randint(1,2*g+1))%p
            x,y=owner[i],owner[j]
            if x==y:continue
            a=sorted((set(holes[x])-{i})|{j})
            b=sorted((set(holes[y])-{j})|{i})
            if not valid(a) or not valid(b):continue
            ax,ay=colors(a),colors(b)
            for t in active[x]^ax:
                old,new=(x,y) if t in active[x] else (y,x)
                idx=rows[t].index(old);replace[t,idx]=new
            meta=(i,j,x,y,a,b,ax,ay)
        else:
            t=rng.randrange(p)
            i,j=rng.sample(range(2*g),2)
            if i//2==j//2:continue
            replace[t,i]=rows[t][j];replace[t,j]=rows[t][i]
        net=Counter()
        for t,k in {(t,i//2) for t,i in replace}:
            a,b=rows[t][2*k:2*k+2]
            net[key(a,b)]-=1
            net[key(replace.get((t,2*k),a),replace.get((t,2*k+1),b))]+=1
        diff=sum(int(counts[e]>0)-int(counts[e]+v>0) for e,v in net.items())
        temp=0.08+0.42*(1-step%30000/30000)**2
        if diff>0 and rng.random()>=math.exp(-diff/temp):continue
        if meta:
            i,j,x,y,a,b,ax,ay=meta;owner[i],owner[j]=y,x
            holes[x],holes[y]=a,b;active[x],active[y]=ax,ay
        counts.update(net);score+=diff
        for (t,i),v in replace.items():rows[t][i]=v
        best=min(best,score)
        if score==0:
            cs=[[row[i:i+2] for i in range(0,2*g,2)] for row in rows]
            assert all(len({v for j in range(q) for e in cs[(i+j)%p] for v in e})==2*g*q for i in range(p))
            assert len({tuple(sorted(e)) for cl in cs for e in cl})==p*g
            return dict(q=q,g=g,r=r,colors=cs),best
    return None,best


if __name__=='__main__':
    q,r,g,steps=map(int,sys.argv[1:])
    data,best=run(q,r,g,0,steps)
    print(q,r,g,best)
    if data:
        with Path(__file__).with_name(f'bye_{q}_{r}_{g}.json').open('x') as f:json.dump(data,f)
