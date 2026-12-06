"""Certify the graph6 link input by orbit sizes, with no graph-library dependency."""
import hashlib
import itertools
import math
from collections import Counter
from pathlib import Path


def decode(line):
    assert len(line)==6 and line[0]=='G'
    bits=''.join(f'{ord(c)-63:06b}' for c in line[1:])
    assert bits[28:]=='00'
    pairs = itertools.combinations(range(8), 2)
    return {(i, j) for i, j in pairs if bits[j*(j-1)//2+i] == '1'}


def canonical(edges):
    adj=[set() for _ in range(8)]
    for a,b in edges:
        adj[a].add(b);adj[b].add(a)
    color=[len(a) for a in adj]
    while True:
        signatures=[(color[v],tuple(sorted(color[u] for u in adj[v]))) for v in range(8)]
        names={s:i for i,s in enumerate(sorted(set(signatures)))}
        nxt=[names[s] for s in signatures]
        if len(set(nxt))==len(set(color)):
            color=nxt
            break
        color=nxt
    blocks=[[v for v in range(8) if color[v]==c] for c in sorted(set(color))]
    best=-1
    multiplicity=0
    pairs=list(itertools.combinations(range(8),2))
    for pieces in itertools.product(*(itertools.permutations(b) for b in blocks)):
        order=sum(pieces,())
        code=sum(1<<j for j,(x,y) in enumerate(pairs) if order[x] in adj[order[y]])
        if code>best: best=code;multiplicity=0
        if code==best: multiplicity+=1
    return best,multiplicity


if __name__=='__main__':
    path=Path(__file__).with_name('graph8.g6')
    seen=set();hist=Counter()
    for line in path.read_text().splitlines():
        edges=decode(line)
        encoding,automorphisms=canonical(edges)
        assert encoding not in seen
        seen.add(encoding)
        hist[len(edges)]+=math.factorial(8)//automorphisms
    assert all(hist[k]==math.comb(28,k) for k in range(29))
    print('Input SHA256',hashlib.sha256(path.read_bytes()).hexdigest())
    print('Isomorphism classes:',len(seen),'labeled graphs:',sum(hist.values()))
