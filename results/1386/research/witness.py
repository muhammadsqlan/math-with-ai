"""The board and a direct check from an undirected edge set; uses only Python 3."""
from collections import Counter

WORDS = ("01001","00110","20000","00110","01001","00110","20000","00110","01001")
TYPES = "ABCBABCBA"
V = {(j,r) for j in range(9) for r in range(5)}
LABELS = {(j,r):int(WORDS[j][r]) for j,r in V}
EDGES = (
    {frozenset(((j,r),(j,(r+1)%5))) for j,r in V}
    | {frozenset(((j,r),(j+1,r))) for j,r in V if j<8}
)
NEIGHBORS = {v:{u for edge in EDGES if v in edge for u in edge if u!=v} for v in V}
SUMS = {v:sum(LABELS[u] for u in NEIGHBORS[v]) for v in V}
def audit():
    assert (len(V),len(EDGES))==(45,85)
    assert all(len(NEIGHBORS[j,r])==(3 if j in (0,8) else 4) for j,r in V)
    assert all(frozenset(((j,0),(j,4))) in EDGES for j in range(9))
    assert not any(frozenset(((0,r),(8,r))) in EDGES for r in range(5))
    assert Counter(LABELS.values())=={0:29,1:14,2:2}
    assert Counter(SUMS[v] for v in V if LABELS[v]==0)=={2:27,3:2}
    assert sum(LABELS.values())==18 and 3*18 < (9+2)*5
    assert tuple(dict(A="01001",B="00110",C="20000")[k] for k in TYPES)==WORDS
    print("45 vertices | 85 edges | 29 zeros | neighbor sums {2:27,3:2} | weight 18 | 54 < 55")
if __name__=="__main__":
    audit()
