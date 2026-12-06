"""Compute integer translations of even closed walks in a periodic partition."""
import itertools
import math
import random


def voltage_gcd(blocks,h):
    base=sum(map(len,blocks))
    info={a%base:(j,a) for j,block in enumerate(blocks) for a in block}
    assert len(info)==base
    edges=[[] for _ in blocks]
    for residue,(j,a) in info.items():
        k,b=info[(h-residue)%base]
        edges[j].append((k,(h-a-b)//base))
    # The affine constant at an endpoint is updated by x -> w-x.
    # Convert to additive increments using the parity of the endpoint.
    potential={(0,0):0}
    stack=[(0,0)]
    divisor=0
    while stack:
        j,parity=stack.pop()
        for k,w in edges[j]:
            target=(k,1-parity)
            v=potential[j,parity]+(w if parity else -w)
            if target in potential:
                divisor=math.gcd(divisor,v-potential[target])
            else:
                potential[target]=v
                stack.append(target)
    return divisor if len(potential)==2*len(blocks) else None


def partitions(remaining):
    if not remaining:
        yield []
        return
    a,*rest=remaining
    for b,c in itertools.combinations(rest,2):
        for tail in partitions([v for v in rest if v!=b and v!=c]):
            yield [[a,b,c]]+tail


def search():
    rng=random.Random(91)
    bases=list(partitions(list(range(9))))
    for trial in range(100000):
        motif=rng.choice(bases)
        if trial>=300:
            motif=[[x+9*rng.randint(-1,1) for x in block] for block in motif]
        d=[voltage_gcd(motif,h) for h in range(9)]
        if all(x and (x&(x-1))==0 for x in d):
            return motif,d,trial
    return None


if __name__=='__main__': print(search())
