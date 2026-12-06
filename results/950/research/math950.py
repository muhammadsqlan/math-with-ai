"""Vertex labels, differences and sorted block order for this windmill family."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TITLE = "The Windmill That Counts to 27"
STEM = "950 - The Windmill That Counts to 27"
FPS = 20

def labels(k):
    if k < 1:
        raise ValueError("Use a positive number of pairs.")
    groups = {"triangle": [(0, 5*k+2, 7*k+3)], "blue": [], "gold": []}
    for i in range(k):
        groups["blue"].append((0, i+1, 5*k+4+2*i, 3*k+2+i, k+2+2*i, 8*k+4+i))
        groups["gold"].append((0, 10*k+4+i, 5*k+3+2*i, 9*k+4+i, k+1+2*i, 11*k+4+i))
    return groups

def differences(cycle):
    return tuple(abs(a-b) for a,b in zip(cycle, cycle[1:]+cycle[:1]))

# (color, clockwise edge position, starting vertex is the hub).
BLOCKS = [
    [("blue",1),("blue",4),("triangle",2)],
    [("blue",3),("gold",3),("gold",2),("triangle",1)],
    [("blue",2),("blue",5),("triangle",3)],
    [("gold",4),("blue",6),("gold",5),("gold",1),("gold",6)]
]

def block_values(k):
    rows = labels(k)
    return [[tuple(sorted(differences(c)[pos-1] for c in rows[col])) for col,pos in row]
            for row in BLOCKS]

def inspect(k):
    rows = labels(k)
    cycles = [cycle for family in rows.values() for cycle in family]
    vertices = [0] + [v for cycle in cycles for v in cycle[1:]]
    q = 12*k+3
    edges = [d for cycle in cycles for d in differences(cycle)]
    assert len(vertices) == len(set(vertices)) == 10*k+3
    assert min(vertices)==0 and max(vertices)<=q
    assert sorted(edges) == list(range(1,q+1))
    assert [v for row in block_values(k) for block in row for v in block] == list(range(1,q+1))
    if k==2:
        assert cycles == [(0,12,17),(0,1,14,8,4,20),(0,2,16,9,6,21),
                          (0,24,13,22,3,26),(0,25,15,23,5,27)]
        assert [differences(c) for c in cycles] == [(12,5,17),(1,13,6,4,16,20),(2,14,7,3,15,21),
                    (24,11,9,19,23,26),(25,10,8,18,22,27)]
    return {"pairs":k, "q":q, "cycles":[{"vertices":c,"differences":differences(c)} for c in cycles]}

if __name__=="__main__":
    for k in range(1,101):
        inspect(k)
    print(json.dumps(inspect(2),indent=2))
