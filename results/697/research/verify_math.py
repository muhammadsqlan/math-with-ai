"""Exact rational checks for the worked examples and a separate check of the published total."""
from fractions import Fraction as F

V,W="1000","0110"

def wins(word,target):
    return word.endswith(target) and all(V not in word[:k] and W not in word[:k]
                                         for k in range(len(word)))

def weight(word,p):
    return p**word.count("1")*(1-p)**word.count("0")

def check():
    assert [k for k in range(1,6) if V in "10110"[:k] or W in "10110"[:k]]==[5]
    assert all(wins(s,V) for s in ("1000","01000","11000"))
    B=("0110","10110","00110")
    assert all(wins(s,W) for s in B)
    p=F(1,10)
    assert weight(V,p)==F(729,10000)
    values=[weight(x,1-p) for x in B]
    assert values==[F(81,10000),F(729,100000),F(81,100000)]
    assert sum(values)==F(162,10000)<3*p*p<weight(V,p)
    # Independent recurrence certificate for the published P_p(V)=1-p.
    # States remember the longest suffix that is a proper prefix of a target.
    # The absorbing states are V=1 and W=0.
    states=("","1","10","100","0","01","011")
    def next_state(s,ch):
        ext=s+ch
        if ext.endswith(V) or ext.endswith(W):
            return ext[-4:]
        return max((a for a in states if ext.endswith(a)),key=len)
    for n in range(1,11):
        p=F(n,11)
        q=1-p
        D=1-p*q*q
        a=q/D
        c=(1-p*q)*a
        values={V:F(1),W:F(0),"":q,"1":a,"10":a,"100":p*c+q,"0":c,"01":c,"011":p*a}
        for s in states:
            assert values[s]==q*values[next_state(s,"0")]+p*values[next_state(s,"1")]
    # After multiplying by the common denominator D every recurrence residual
    # has polynomial degree at most 5. The ten exact interior tests therefore
    # establish the polynomial identities. D>0 on (0,1). Disjoint four-toss
    # blocks give almost-sure absorption, so the bounded solution is unique.
    return {"first_hit_stream":"10110","first_hit_toss":5,"left_history":"729/10000",
            "right_three_total":"162/10000","right_three_ceiling":"3/100",
            "published_total":"1-p; seven-state recurrence also checked separately"}
if __name__=="__main__":
    print(check())
