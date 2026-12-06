"""Construct isomorphism representatives by one-vertex augmentation.
The extension table carries an explicit vertex permutation for every augmentation.
"""
from itertools import permutations, product
from pathlib import Path
import sys


def canonical(g, n):
    pairs = [(x,y) for y in range(n) for x in range(y)]
    adj = [0]*n
    for j,(x,y) in enumerate(pairs):
        if (g>>j)&1:
            adj[x] |= 1<<y
            adj[y] |= 1<<x
    colors = [a.bit_count() for a in adj]
    while True:
        sig = [(colors[x],tuple(sorted(colors[y] for y in range(n) if (adj[x]>>y)&1))) for x in range(n)]
        ids = {s:i for i,s in enumerate(sorted(set(sig)))}
        new = [ids[s] for s in sig]
        if len(set(colors)) == len(ids):
            colors = new
            break
        colors = new
    blocks = [list(permutations(i for i,c in enumerate(colors) if c==j)) for j in sorted(set(colors))]
    best = -1
    for pieces in product(*blocks):
        perm = sum(pieces,())
        code = sum(1<<j for j,(x,y) in enumerate(pairs) if adj[perm[x]]>>perm[y]&1)
        if code > best:
            best, witness = code,perm
    return best, sum(v<<(3*i) for i,v in enumerate(witness))


def line(data):
    return '#['+',\n'.join(','.join(map(str,data[i:i+64])) for i in range(0,len(data),64))+']'


def main(folder):
    reps = [0]
    sizes = [1]
    for n in range(8):
        nxt, locations, transports = [],{},[]
        for old in reps:
            for neighbors in range(1<<n):
                g = old | neighbors<<(n*(n-1)//2)
                code, perm = canonical(g,n+1)
                if code not in locations:
                    locations[code] = len(nxt)
                    nxt.append(code)
                transports.append((locations[code]<<24) | perm)
        with (folder / f'Catalogue{n+1}.lean').open('x') as f:
            f.write('import Std\nnamespace Workings.Catalogue\n')
            # Group table literals to limit elaboration depth.
            for kind, arr in [('reps',nxt),('moves',transports)]:
                names = []
                for j in range(0,len(arr),256):
                    name = f'{kind}{n+1}At{j}'
                    f.write(f'def {name} : Array Nat := {line(arr[j:j+256])}\n')
                    names.append(name)
                f.write(f'def {kind}{n+1} : Array Nat := (#['+','.join(names)+'] : Array (Array Nat)).flatten\n')
            f.write('end Workings.Catalogue\n')
        reps = nxt
        sizes.append(len(nxt))
        print(n+1, len(reps), len(transports),flush=True)
    assert sizes == [1,1,2,4,11,34,156,1044,12346]


if __name__ == '__main__':
    main(Path(sys.argv[1]))
