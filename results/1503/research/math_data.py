"""Finite data used by the film. Coordinates are zero-indexed."""
from itertools import combinations, product

OFFSETS=((0,28,38),(11,32,43),(22,33,54),(27,37,65))
def letter(r,c):return chr(65+4*r+c)
def word_blocks():
    blocks=[[],[]]
    for r,c in product(range(4),repeat=2):
        i,p=divmod(c-r,2)
        for v in OFFSETS[r]:blocks[p].append((12*i+v,letter(r,c)))
    return ["".join(ch for _,ch in sorted(group)) for group in blocks]

def positions(name):
    r,c=divmod(ord(name)-65,4);i,_=divmod(c-r,2)
    return tuple(12*i+x for x in OFFSETS[r])

def windows(r,s):
    a,b=OFFSETS[r],OFFSETS[s]
    b_first=(max(a[0]-b[1],a[1]-b[2]),min(x-y for x,y in zip(a,b)))
    a_first=(max(x-y for x,y in zip(a,b)),min(a[1]-b[0],a[2]-b[1]))
    return b_first,a_first

def self_check():
    assert sorted(q%12 for row in OFFSETS for q in row)==list(range(12))
    assert word_blocks()==["AIFCNIKHNPAFKPACIFHCNKHP","EBMJGDMOEJLOBEGLBDMJGDOL"]
    w="".join(word_blocks())
    for a,b in combinations("ABCDEFGHIJKLMNOP",2):
        proj=[x for x in w if x in (a,b)]
        assert len(proj)==6
        ra,ca=divmod(ord(a)-65,4);rb,cb=divmod(ord(b)-65,4)
        assert all(x!=y for x,y in zip(proj,proj[1:]))==(abs(ra-rb)==abs(ca-cb))
    assert windows(0,2)==((-26,-22),(-5,5))
    for r,s in product(range(4),repeat=2):
        iv=windows(r,s)
        surviving={d for d in range(-6,7) if any(lo<12*d<hi for lo,hi in iv)}
        assert surviving==({0,r-s} if r!=s else set())
    print("Verified the displayed 4 × 4 word, all 120 pairs, and all row-pair intervals.")

if __name__=="__main__":self_check()
