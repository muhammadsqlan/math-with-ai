"""Exact emptiness check for reflected unions of the blocks {3i,3i+1,3i+5}."""
from collections import defaultdict
from itertools import product


def automaton(d):
    # A boundary state tracks previous bit, whether any bit was 1, and parity
    # of ordinary blocks. Ordinary block i emits b_i,b_i,b_{i-1}.
    state0=('b',0,False,0)
    final=('final',)
    arcs=set()
    for prev,seen,parity in product(range(2),range(2),range(2)):
        start=('b',prev,seen,parity)
        for bit in (0,1):
            x=('x',prev,seen,parity,bit)
            y=('y',prev,seen,parity,bit)
            dest=('b',bit,bool(seen or bit),1-parity)
            arcs.update([(start,bit,x),(x,bit,y),(y,prev,dest)])
        # n=3*(ordinary+1)+d must be odd, hence ordinary and d have same parity.
        if seen and parity==d%2:
            label=[0,0,prev]+[0]*d
            cur=start
            for j,a in enumerate(label):
                dest=final if j==len(label)-1 else ('tail',prev,parity,j)
                arcs.add((cur,a,dest))
                cur=dest
    return state0,final,arcs


def palindrome_test(d):
    start,final,edges=automaton(d)
    states={a for a,_,_ in edges}|{b for _,_,b in edges}
    back=defaultdict(list)
    forth=defaultdict(list)
    pairs={(s,s) for s in states}|{(s,t) for s,_,t in edges}
    for s,a,t in edges:
        back[t,a].append(s)
        forth[s,a].append(t)
    stack=list(pairs)
    while stack:
        a,b=stack.pop()
        for bit in (0,1):
            for u in back[a,bit]:
                for v in forth[b,bit]:
                    if (u,v) not in pairs:
                        pairs.add((u,v))
                        stack.append((u,v))
    mid=[s for s in states if (start,s) in pairs and (s,final) in pairs]
    return len(states),len(edges),len(pairs),mid


if __name__=='__main__':
    for d in (0,1,2):
        print(d,palindrome_test(d))
