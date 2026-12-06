"""Independent maximal-clique enumeration for the nine-point matching lemma."""
from itertools import combinations
from pathlib import Path
from check_links import decode


def subsets(k):
    return [sum(1<<i for i in t) for t in combinations(range(8),k)]


triples=subsets(3)
all_bits=(1<<56)-1
incidence=[sum(1<<j for j,t in enumerate(triples) if t>>v&1) for v in range(8)]
seven_masks=[511^(1<<a)^(1<<b) for a,b in combinations(range(9),2)]
inside=[sum(1<<j for j,t in enumerate(triples) if t&~s==0) for s in seven_masks]
split_pairs={p:[] for p in subsets(2)}
for i,j in combinations(range(56),2):
    if triples[i]&triples[j]==0: split_pairs[255^(triples[i]|triples[j])].append((i,j))


def possible(link, seven_limit=27, regular_limit=16):
    degree=len(link)
    pair_masks={1<<i|1<<j for i,j in link}
    adj=[all_bits^(1<<j) for j in range(56)]   # compatibility of GOOD triples
    for p in pair_masks:
        for i,j in split_pairs[p]:
            adj[i]^=1<<j; adj[j]^=1<<i
    base_deg=[sum(bool(p>>v&1) for p in pair_masks) for v in range(8)]
    base7=[sum(bool(s&256) and p&~s==0 for p in pair_masks) for s in seven_masks]

    def search(chosen,cand,done):
        sup=chosen|cand
        if degree+sup.bit_count()<49: return False
        mindeg=min(base_deg[i]+(sup&mask).bit_count() for i,mask in enumerate(incidence))
        if mindeg<max(9,degree): return False
        low=int(degree<28-regular_limit)
        low+=sum(base_deg[i]+(sup&mask).bit_count()<28-regular_limit
                 for i,mask in enumerate(incidence))
        if low>1: return False
        if any(b+(sup&m).bit_count()<35-seven_limit for b,m in zip(base7,inside)): return False
        if not cand: return not done
        # A proper greedy coloring of the compatibility graph bounds clique size.
        uncolored=cand
        colors=0
        while uncolored:
            colors+=1
            independent=uncolored
            while independent:
                b=independent&-independent; i=b.bit_length()-1
                uncolored^=b
                independent &= ~b & ~adj[i]
        if degree+chosen.bit_count()+colors<49:return False
        union=cand|done
        # Any maximal clique extension contains the pivot or a non-neighbor.
        k=(union&-union).bit_length()-1
        branch=cand&~adj[k]
        while branch:
            b=branch&-branch; i=b.bit_length()-1
            if search(chosen|b,cand&adj[i],done&adj[i]): return True
            cand^=b; done|=b; branch^=b
        return False
    return search(0,all_bits,0)


if __name__=='__main__':
    # Two non-matching families survive if the relevant structural filter is lifted.
    two_cover={(a,b) for a,b in combinations(range(8),2) if a<2 or b<2}
    five_core=set(combinations(range(5),2))
    assert possible(two_cover,seven_limit=35)
    assert possible(five_core,regular_limit=19)
    examined=0
    for line in Path(__file__).with_name('graph8.g6').read_text().splitlines():
        graph=decode(line)
        if 9<=len(graph)<=18:
            examined+=1
            assert not possible(graph),line
    print('Examined',examined,'link classes. Zero exceptions. Both positive controls passed.')
