"""All two-new-label extensions that preserve the fixed 14-element ladder."""
from collections import Counter
from fractions import Fraction
from poset import balance, extensions, ladder


def solve():
    base=ladder(14)
    base_pairs=[(1<<i)|(1<<j) for j in range(14) for i in range(j)
                if not base[j]>>i&1]
    counts=Counter()
    minima={}
    minima_count=Counter()
    for first,lo,hi in extensions(base):
        inc1=((1<<14)-1) & ~(lo|hi)
        triples=[mask|(1<<14) for mask in base_pairs if not mask&~inc1]
        pairs=base_pairs+[(1<<i)|(1<<14) for i in range(14) if inc1>>i&1]
        for second,lo2,hi2 in extensions(first):
            comp=lo2|hi2
            width=2
            if triples or any(mask&comp==0 for mask in pairs): width=3
            if any(mask&comp==0 for mask in triples): width=4
            val,orders=balance(second)
            counts[width]+=1
            if width not in minima or val<minima[width][0]:
                minima[width]=(val,lo,hi,lo2,hi2,orders)
                minima_count[width]=0
            if val==minima[width][0]: minima_count[width]+=1
    for w in sorted(counts):
        print('Width, count, minimum, frequency, witness:',w,counts[w],minima[w][0],
              minima_count[w],minima[w][1:],flush=True)
    print('Total:',sum(counts.values()),flush=True)


if __name__=='__main__': solve()
