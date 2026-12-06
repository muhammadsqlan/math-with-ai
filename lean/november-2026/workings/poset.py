"""Exact all-pair probabilities for every labeled one-point extension of a ladder."""
from collections import Counter
from fractions import Fraction
from itertools import permutations


def ladder(n):
    # Rails i -> i+2. Two missing rungs, at 1 and n-5, as in L_{14,1,9}.
    lower = [0]*n
    broken = {1,n-5}
    for j in range(n):
        for step in (2,3):
            i = j-step
            if i>=0 and (step==2 or i not in broken):
                lower[j] |= lower[i] | (1<<i)
    return lower


def ideals(pred):
    forward={0:1}
    layers=[[0]]
    transitions={}
    for _ in pred:
        next_layer=set()
        for mask in layers[-1]:
            edges=[]
            for x, parents in enumerate(pred):
                bit=1<<x
                if mask&bit or parents&~mask: continue
                nxt=mask|bit
                edges.append((x,nxt))
                forward[nxt]=forward.get(nxt,0)+forward[mask]
                next_layer.add(nxt)
            transitions[mask]=edges
        layers.append(sorted(next_layer))
    return forward,layers,transitions


def balance(pred):
    forward,layers,moves=ideals(pred)
    full=(1<<len(pred))-1
    backward={full:1}
    before=[[0]*len(pred) for _ in pred]
    for layer in reversed(layers[:-1]):
        for mask in layer:
            backward[mask]=sum(backward[nxt] for _,nxt in moves[mask])
            for y,nxt in moves[mask]:
                ways=forward[mask]*backward[nxt]
                prev=mask
                while prev:
                    bit=prev&-prev
                    before[bit.bit_length()-1][y]+=ways
                    prev^=bit
    total=forward[full]
    for j in range(len(pred)):
        for i in range(j):
            assert before[i][j]+before[j][i]==total
    numerator=max(min(before[i][j],before[j][i])
                  for j in range(len(pred)) for i in range(j))
    return Fraction(numerator,total),total


def extensions(pred):
    n=len(pred)
    full=(1<<n)-1
    down=list(ideals(pred)[0])
    for lower in down:
        # An upset equals the complement of an ideal.
        for rest in down:
            upper=full^rest
            if lower&upper: continue
            if any(lower&~pred[u] for u in range(n) if upper>>u&1): continue
            yield [p | (1<<n if upper>>u&1 else 0) for u,p in enumerate(pred)]+[lower],lower,upper


def crosscheck():
    for sub,_,_ in extensions(ladder(4)):
        n=len(sub)
        orders=[s for s in permutations(range(n)) if all(s.index(x)<s.index(y)
                for y in range(n) for x in range(n) if sub[y]>>x&1)]
        best=max(min(k,len(orders)-k) for j in range(n) for i in range(j)
                 for k in [sum(s.index(i)<s.index(j) for s in orders)])
        assert balance(sub)==(Fraction(best,len(orders)),len(orders))


if __name__=='__main__':
    crosscheck()
    base=ladder(14)
    assert balance(base)[0]==Fraction(254,725)
    counts=Counter()
    widths=Counter()
    three_counts=Counter()
    best_three=None
    best_overall=None
    pair_masks=[(1<<i)|(1<<j) for j in range(14) for i in range(j)
                if not base[j]>>i&1]
    for pos,low,high in extensions(base):
        val,total=balance(pos)
        width=3 if any(mask&(low|high)==0 for mask in pair_masks) else 2
        counts[val]+=1
        widths[width]+=1
        if width==3: three_counts[val]+=1
        item=(val,low,high,total)
        if best_overall is None or item<best_overall: best_overall=item
        if width==3 and (best_three is None or item<best_three): best_three=item
    print('Base balance and number of orders:',balance(base))
    print('Total labeled extensions:',sum(counts.values()),'by width:',dict(widths))
    print('Minimum, count:',min(counts),counts[min(counts)])
    print('First minimizing witness (balance, lower mask, upper mask, orders):',best_overall)
    print('Width-three minimum and witness:',best_three,'multiplicity:',three_counts[best_three[0]])
    print('Violations:',sum(k for b,k in counts.items() if 3*b<1))
