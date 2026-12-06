"""Reproduce the worked example using distinct direct counts."""
from itertools import permutations, product
from collections import Counter
from math import factorial

def record_positions(labels, arrows):
    current = labels[0]
    kept = [0]
    for i, arrow in enumerate(arrows, 1):
        x = labels[i]
        if (x > current if arrow == "+" else x < current):
            current = x
            kept.append(i)
    return kept

def weak_count(arrows, colors):
    def allowed(vals):
        return all((x <= y if e == "+" else y <= x) for x,y,e in zip(vals, vals[1:], arrows))
    return sum(allowed(vals) for vals in product(range(1, colors+1), repeat=len(arrows)+1))

def validate_math():
    example = (1,2,4,3)
    assert record_positions(example,"+-+") == [0,1,3]
    counts = []
    for signs, expected in [("+-+",[2,7,10,5]),("+++",[6,11,6,1])]:
        stat = Counter(len(record_positions(p,signs)) for p in permutations(range(1,5)))
        row = [stat[k] for k in range(1,5)]
        assert row == expected and sum(row) == factorial(4)
        for t in range(5):
            assert sum(c*t**k for k,c in enumerate([0]+row)) == factorial(4)*weak_count(signs,t)
        counts.append(row)
    a,s=counts
    assert [a[i+1]*s[i]-a[i]*s[i+1] for i in range(3)] == [20,68,20]
    assert weak_count("+-+",3) == 31
    assert 4*11-5*6 == (3-1)*(3**2-2*1) == 14
    assert [len(record_positions(p,"+++")) for p in [(1,3,2,4),(3,1,2,4)]] == [3,2]
    assert [(3 if k<=2 else k, k>2) for k in range(1,5)] == [(3,False),(3,False),(3,True),(4,True)]
    return {"example_records":[1,2,3],"record_positions":[1,2,4],"fence":a,"chain":s,
            "fillings_with_three_values":31,"cross_product_gaps":[20,68,20]}

if __name__=="__main__":
    print(validate_math())
