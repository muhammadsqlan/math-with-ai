"""Recheck the exact examples used in the film without a graph package."""
from itertools import combinations, product

A="0002100010001200001010"
B="01010"
S="001010"
def good(word):
    n=len(word)
    return all(int(v) or sum(int(word[(i+d)%n]) for d in (-3,-1,1,3))==2 for i,v in enumerate(word))
def walk(block):
    s=S
    for g in block:
        a,b,c,d,e,f=map(int,s)
        assert d or a+c+e+int(g)==2
        s=s[1:]+g
    assert s==S
def exhaust(n,w):
    seen=0
    for j in range(w//2+1):
        for T in combinations(range(n),j):
            f=[0]*n
            for x in T:f[x]=2
            for U in combinations([i for i in range(n) if not f[i]],w-2*j):
                for x in U:f[x]=1
                assert not good(f)
                for x in U:f[x]=0
                seen+=1
    return seen
def main():
    for u,w in [("011011000110",6),("00110011011000110",8),(A,9),(A+B,11),(A+B+B,13)]:
        assert good(u) and good(u*5) and sum(map(int,u))==w
    walk(A);walk(B)
    assert exhaust(12,5)==3432 and exhaust(17,7)==165104
    print("Math verified: the small words, all zero checks, all 168536 exceptional candidates, both spliced blocks, and the copy examples.")
if __name__=="__main__":main()
