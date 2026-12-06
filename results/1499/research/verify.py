"""Recheck the two examples, the six-cell symbolic cancellation, and the exact endpoints."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

def check():
    coords=[(0,0),(4,0),(1,1),(3,1),(1,-1),(3,-1)]
    def labels(x,y):return x,y,x+y,x-y
    forms=[labels(x,y) for x,y in coords]
    survivors=[[k for k,v in Counter(row).items() if v%2] for row in zip(*forms)]
    assert survivors==[[0,4],[],[],[]]
    tags=[{2,5},{2,3},{4,6},{0,2}]
    def score(x,y):
        return sum((i%7 in family) for i,family in zip(labels(x,y),tags))
    hist=[sum(score(x,y)==j for x,y in product(range(7),repeat=2)) for j in range(5)]
    assert hist==[11,25,9,3,1] and score(2,2)==4 and score(4,5)==0
    assert [score(x+1,y+3) for x,y in coords]==[2,3,2,1,4,3]
    assert [x for x in range(7) if score(x,1)%2]==[1,2]
    for x,y,t in product(range(7),repeat=3):
        parity=sum(score(x+i*t,y+j*t) for i,j in coords)%2
        assert parity==((x in tags[0]) != ((x+4*t)%7 in tags[0]))
    assert sum((score(i,1)-score(j,1))%2 for i,j in product(range(7),repeat=2))==20
    mean=sum(i*c for i,c in enumerate(hist))/F(49)
    v=sum(c*(i-mean)**2 for i,c in enumerate(hist))/F(49)
    assert mean==F(8,7) and abs(mean-2)==F(6,7) and v==F(40,49)
    assert 49*(9*v-1)/80==F(311,80) and hist[1]+hist[3]==28
    target=F(11357,100000);m=F(1,10);h=F(1,2)
    assert F(9,10)+F(249,320)*m*m <= 8*target
    assert 1-m+F(3,4)*m*m <= 8*target
    assert (1-h*h/4)/(8+2*h*h) <= target
    assert 441*target==F(5008437,100000) and int(441*target)==50 and 441//8==55
    return dict(symbolic_odd_multiplicities=survivors,seven_board_histogram=hist,
                seven_board_translated_checks=7**3,seven_board_odd_count=28,
                example_row_mismatched_draws=20,example_21_by_21_upper_count=50,
                three_exact_rational_comparisons="passed",scope="11357/100000 per army for odd toroidal boards")
if __name__=="__main__":print(json.dumps(check(),indent=2))
