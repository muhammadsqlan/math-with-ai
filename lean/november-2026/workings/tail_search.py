"""Look for a short fixed tail that breaks circular reflection in every order."""
from itertools import combinations, product
from collections import defaultdict
from wild_lift import partitions


def check(tail, d, want_details=False):
    # -1 denotes position 2, the other entries are offsets from 3k.
    length=sum(map(len,tail))
    t=(length-d)//3
    parity=(1-t-d)%2
    start=(0,0,0)
    final=('f',)
    edges=set()
    for prev,seen,odd in product(range(2),repeat=3):
        src=(prev,seen,odd)
        for b in (0,1):
            x=('x',prev,seen,odd,b)
            y=('y',prev,seen,odd,b)
            edges.update([(src,b,x),(x,b,y),(y,prev,(b,int(seen or b),1-odd))])
        if odd!=parity: continue
        for other in product(range(2),repeat=t-1):
            bits=(0,)+other
            if not seen and not any(bits): continue
            buffer=[None]*length
            buffer[2]=prev
            for group,bit in zip(tail,bits):
                for j in group:
                    if j!=-1: buffer[j]=bit
            cur=src
            for j,b in enumerate(buffer):
                suffix=tuple(buffer[j+1:])
                nxt=('tail',suffix) if suffix else final
                edges.add((cur,b,nxt))
                cur=nxt
    states={s for s,_,_ in edges}|{v for _,_,v in edges}
    left=defaultdict(list)
    right=defaultdict(list)
    for s,b,v in edges:
        left[v,b].append(s); right[s,b].append(v)
    pairs={(s,s) for s in states}|{(s,v) for s,b,v in edges}
    stack=list(pairs)
    while stack:
        s,v=stack.pop()
        for b in (0,1):
            for x in left[s,b]:
                for y in right[v,b]:
                    if (x,y) not in pairs:
                        pairs.add((x,y));stack.append((x,y))
    crossings=sum((start,s) in pairs and (s,final) in pairs for s in states)
    return (len(states),len(edges),len(pairs),crossings) if want_details else crossings==0


if __name__=='__main__':
    for t in (2,3,4):
        length=3*t
        xs=[-1,0,1]+list(range(3,length))
        for tail in partitions(xs):
            if check(tail,0):
                print(t,tail,check(tail,0,True),flush=True)
                raise SystemExit
        print('No tail for',t,flush=True)
