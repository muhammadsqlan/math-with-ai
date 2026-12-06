"""The reviewed graph and its two exact certificates. Capital letters label vertices."""
from fractions import Fraction
from collections import Counter
from itertools import combinations

# All positions are on a single fixed, crossing-free embedding.
POS = {
    "A": (595, 296), "B": (595, 526), "C": (248, 781), "D": (942, 781),
    "U": (421.5, 538.5), "V": (768.5, 538.5),
    "S": (421.5, 653.5), "T": (768.5, 653.5),
    "P": (181, 469), "Q": (1009, 469),
}
UNIT = ("SC", "TD", "UP", "VQ")
THIRD = ("UC", "VD")
TWO = ("AB", "CD", "AU", "AV", "BS", "BT")
GROUPS = (UNIT, THIRD, TWO)
EDGES = UNIT + THIRD + TWO
LOOP = ("BS", "SC", "CD", "TD", "BT")
LOOP_VERTICES = ("B","S","C","D","T")
FRACTION = {e: Fraction(w,3) for g,w in zip(GROUPS,(3,1,2)) for e in g}
MID = {
    "AB": (595,411), "CD": (595,781), "AU": (512,411), "AV": (678,411),
    "BS": (508,590), "BT": (682,590), "SC": (337,716), "TD": (853,716),
    "UP": (301,504), "VQ": (889,504), "UC": (335,659), "VD": (855,659),
}
# Oriented for the teaching animation. Each forest is an undirected edge set.
TRACES = (
    ("PU","UA","AV","VQ", "CS","SB","BT","TD"),
    ("PU","UC","CS","CD","DT","TB","BA","AV","VQ"),
    ("QV","VD","DT","DC","CS","SB","BA","AU","UP"),
)

def canonical(e):
    return e if e in EDGES else e[::-1]

FORESTS = tuple(frozenset(canonical(e) for e in t) for t in TRACES)
DEGREE = {v:sum(w for e,w in FRACTION.items() if v in e) for v in POS}

def dual_counts(stage):
    c = Counter()
    for e in EDGES:
        if stage >= 1: c[e] += sum(i in e for i in "ACD")
        if stage >= 2: c[e] += 2*sum(i in e for i in "BUV")
        if stage >= 3: c[e] += e in LOOP
        if stage >= 4: c[e] += e in UNIT
    return c

def verify_drawing():
    # Double the coordinates to make every orientation test integral.
    pts={v:tuple(int(2*x) for x in p) for v,p in POS.items()}
    assert len(set(pts.values()))==len(pts)
    def turn(a,b,c):
        x,y=pts[a];u,v=pts[b];r,s=pts[c]
        return (u-x)*(s-y)-(v-y)*(r-x)
    def on_segment(v,a,b):
        return turn(a,b,v)==0 and all(min(lo,hi)<=x<=max(lo,hi) for x,lo,hi in zip(pts[v],pts[a],pts[b]))
    for a,b in EDGES:
        assert all(not on_segment(v,a,b) for v in pts if v not in (a,b))
    for e,f in combinations(EDGES,2):
        if set(e)&set(f):continue
        a,b=e;c,d=f
        assert not (turn(a,b,c)*turn(a,b,d)<0 and turn(c,d,a)*turn(c,d,b)<0)

def verify():
    verify_drawing()
    assert len(POS)==10 and len(EDGES)==len(set(EDGES))==12
    assert len(LOOP_VERTICES)==5
    assert set(LOOP)=={e for e in EDGES if set(e)<=set(LOOP_VERTICES)}
    assert sum(FRACTION.values())==Fraction(26,3) and min(FRACTION.values())>=0
    assert all(x<=2 for x in DEGREE.values())
    assert all(FRACTION[e]==Fraction(sum(e in f for f in FORESTS),3) for e in EDGES)
    for forest in FORESTS:
        components={v:{v} for v in POS}
        for a,b in forest:
            assert b not in components[a], "cycle"
            merged=components[a]|components[b]
            for v in merged: components[v]=merged
    checked=0
    for k in range(2,11):
        for s in combinations(POS,k):
            assert sum(FRACTION[e] for e in EDGES if set(e)<=set(s))<=k-1
            checked+=1
    assert checked==1013 and all(n==3 for n in dual_counts(4).values())
    assert 6+12+4+4==26
    print("Exact certificate valid: planar drawing, 3 forests, 1,013 subsets, 10 vertex bounds, 12 upper-bound coefficients.")

if __name__=="__main__":
    verify()

