"""Replay the displayed examples and the rational dual certificate. No trajectory search."""
from fractions import Fraction

ROWS = [y for y in range(27) if y % 3]
COLS = [x for x in range(9) if x % 3]
MULTIPLIERS = [38,36,36,32,36,24,38,48,39,32,42,36,38,30,30,32,54,0]

def check():
    def predecessor(y,a):
        n=(2**a)*y-1
        assert n%3==0
        return n//3
    assert [predecessor(1,a) for a in (2,4,6)]==[1,5,21]
    assert [predecessor(5,a) for a in (1,3,5)]==[3,13,53]
    assert [predecessor(13,a) for a in (2,6)]==[17,277]
    assert Fraction(5,17)+Fraction(5,53)==Fraction(350,901)
    assert pow(2,18,27)==1 and all(pow(2,i,27)!=1 for i in range(1,18))
    assert len(ROWS)==len(MULTIPLIERS)==18 and len(COLS)==6
    assert min(MULTIPLIERS)>=0
    result={}
    for t in (Fraction(1,2),Fraction(51,100)):
        combined=[]
        for x in COLS:
            value=Fraction()
            for y,n in zip(ROWS,MULTIPLIERS):
                first=[a for a in range(1,19) if pow(2,a,27)*y%27==3*x+1]
                assert len(first)==1
                coefficient=3*t**first[0]/(1-t**18)
                value += n*(coefficient-int(y%9==x))
            combined.append(value)
        result[str(t)]=[str(q) for q in combined]
        if t==Fraction(1,2):
            assert all(q==-6 for q in combined)
        else:
            assert max(combined)<Fraction(-67,50)
    return result

if __name__=="__main__":
    import json
    print(json.dumps(check(),indent=2))
