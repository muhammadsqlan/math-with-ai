"""Verify the three-row certificate without a proof assistant."""
from math import gcd
import json
from pathlib import Path
def check():
    rows=json.loads((Path(__file__).with_name("rows.json")).read_text())["rows"]
    assert all(sorted(row)==list(range(14*i+1,14*i+14,2)) for i,row in enumerate(rows))
    seam=[x+42 for x in rows[0]]
    H=[(row[j],row[(j+1)%7]) for row in rows for j in range(7)]
    V=[(row[j],up[j]) for row,up in zip(rows,rows[1:]+[seam]) for j in range(7)]
    assert {abs(x-y) for x,y in H}=={2,4,6,8}
    assert {abs(x-y) for x,y in V}=={8,12,14,16,18}
    masks={p:[{j for j,x in enumerate(row) if x%p==0} for row in rows] for p in (3,7)}
    assert masks[3]==[{1,6},{0,2,4},{3,5}]
    assert masks[7]==[{3},{2},{6}]
    for p,sets in masks.items():
        assert 42%p==0
        for i,J in enumerate(sets):
            assert all((j+1)%7 not in J for j in J)
            assert J.isdisjoint(sets[(i+1)%3])
    for x,y in H+V:
        assert 1008%abs(x-y)==0
        for q in range(24):assert gcd(x+42*q,y+42*q)==1
    return {"rows":3,"horizontal_edges":len(H),"vertical_edges_including_join":len(V),
            "block_shift":42,"seam_differences":[y-x for x,y in zip(rows[-1],seam)],"certificate":"passed"}
if __name__=="__main__":print(check())
