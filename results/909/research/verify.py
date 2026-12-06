"""Replay the existing 57 witnesses. This module never searches for moves."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path

BOARD = {(i,j,k) for i in range(6) for j in range(6) for k in range(6) if i+j+k==6}
COORDS = sorted(BOARD, key=lambda p:(-p[0],p[2]))
LABELS = "ABCDEFGHIJKLMNOPQRSTUVWXY"
POINT = dict(zip(LABELS,COORDS))
LETTER = {p:c for c,p in POINT.items()}
PERMS = tuple(permutations(range(3)))
SHA = "b516a360d66801d96c02dbfff5557a0a3e16a45df2b152750171037b06f7dace"

def image(ch,order):
    return LETTER[tuple(POINT[ch][i] for i in order)]

def build_evidence():
    data = Path(__file__).with_name("witnesses.txt").read_bytes()
    assert sha256(data).hexdigest()==SHA
    coverage=[]; seen=set(); example=[]; game_states=[]; checked=0; reps=0
    for line in data.decode("ascii").splitlines():
        pair, actions=line.split()
        assert len(pair)==2 and len(actions)==42
        reps+=1
        for order in PERMS:
            target="".join(sorted(image(c,order) for c in pair))
            occupied=set(LABELS)-set(target)
            trace=[]; states=[occupied.copy()]
            for a,b in zip(actions[::2],actions[1::2]):
                s,d=image(a,order),image(b,order)
                x,y=POINT[s],POINT[d]
                assert sorted(q-p for p,q in zip(x,y))==[-2,0,2]
                m=LETTER[tuple((p+q)//2 for p,q in zip(x,y))]
                assert s in occupied and m in occupied and d not in occupied
                occupied=(occupied-{s,m})|{d}
                states.append(occupied.copy()); trace.append((s,m,d)); checked+=1
            assert occupied==set(target)
            if target not in seen: coverage.append(target); seen.add(target)
            if pair=="AB" and order==(0,1,2): example=trace;game_states=states
    assert seen=={"".join(x) for x in combinations(LABELS,2)}
    assert (reps,checked,len(seen))==(57,7182,300)
    return example,game_states,coverage

def verify():
    moves,states,coverage=build_evidence()
    assert moves[0]==("F","C","A") and states[0]==set(LABELS)-{"A","B"} and states[-1]=={"A","B"}
    assert [len(s) for s in states]==list(range(23,1,-1))
    return {"record_sha256":SHA,"representatives":57,"replays":342,"jumps":7182,"distinct_pairs":len(coverage),"worked_example":["".join(q) for q in moves]}

if __name__=="__main__":
    print(verify())
