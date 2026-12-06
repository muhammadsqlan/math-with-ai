"""Check the nine-weighing light/real alternator certificate.
Usage: python certificate.py              (standard library replay)
       python certificate.py --rebuild    (also requires NumPy and SciPy)
Rows are coin labels in file order. L/R are left/right pan and O is off.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXPECTED = "660746ef9746ea40e536870173f78d2b0fa85bb4cb98ecb25e07a31e36fc002f"

def readings(word, light):
    output = []
    for pan in word:
        output.append(pan if light and pan != "O" else "=")
        if pan != "O":
            light = not light
    return "".join(output)

def rebuild():
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.sparse.csgraph import min_weight_full_bipartite_matching
    words, blocks = [], {}
    for support in range(1, 512):
        if support & (support << 1):
            continue
        places = [i for i in range(9) if support >> i & 1]
        start = len(words)
        for tail in product("LR", repeat=len(places)-1):
            word = ["O"]*9
            for i, sign in zip(places, ("L", *tail)):
                word[i] = sign
            words.append("".join(word))
        blocks[support] = range(start, len(words))
    rows = list(range(len(words)))
    cols = rows.copy()
    costs = [2]*len(words)
    for mask in range(1,512):
        marks = [1 << i for i in range(9) if mask >> i & 1]
        if len(marks) < 2:
            continue
        for i in blocks[sum(marks[::2])]:
            for j in blocks[sum(marks[1::2])]:
                rows.extend((i,j))
                cols.extend((j,i))
                costs.extend((1,1))
    mat = coo_matrix((np.array(costs,dtype=np.int32), (rows,cols)),
                     shape=(len(words),len(words))).tocsr()
    aa, bb = min_weight_full_bipartite_matching(mat)
    flip = str.maketrans("LR","RL")
    result = ["O"*9]
    for i,j in zip(aa,bb):
        if i != j:
            v = words[j].translate(flip)
            result.append("".join(y if x=="O" else x for x,y in zip(words[i],v)))
    return result

def upper():
    # Split reading strings by endpoint tilts and number of tilts.
    counts = Counter()
    allowed = set()
    for chars in product("=LR",repeat=9):
        tilt = [x != "=" for x in chars]
        if any(a and b for a,b in zip(tilt,tilt[1:])):
            continue
        allowed.add("".join(chars))
        counts[tilt[0],tilt[-1],sum(tilt)] += 1
    assert len(allowed) == 683
    assert (counts[True,True,5],counts[False,False,4]) == (32,16)
    assert (counts[True,True,4],counts[False,False,3]) == (96,80)
    def weight(word):
        tilts = word.count("L") + word.count("R")
        if not tilts:
            return 2
        if word[0] != "=" and word[-1] != "=" and tilts in (4,5):
            return 0
        if word[0] == word[-1] == "=" and tilts in (3,4):
            return 2
        return 1
    assert sum(map(weight,allowed)) == 652
    for word in product("OLR",repeat=9):
        out = {readings(word,state) for state in (True,False)}
        assert out <= allowed and sum(map(weight,out)) >= 2

def replay(rows):
    assert len(rows)==326 and all(len(w)==9 and set(w)<=set("LRO") for w in rows)
    decoder = {}
    for i,word in enumerate(rows,1):
        for phase in (True,False):
            result=readings(word,phase)
            assert decoder.setdefault(result,i)==i
    loads = []
    for col in zip(*rows):
        assert col.count("L")==col.count("R")
        loads.append(col.count("L"))
    assert len(decoder)==651
    print(f"326 labels; 652 phase trials; 651 distinct readings; pans {loads}")
    print("Coin 2:",rows[1],readings(rows[1],True),readings(rows[1],False))
    for i in [50,107,200,300]:
        print(i,rows[i-1],readings(rows[i-1],True),readings(rows[i-1],False))

if __name__ == "__main__":
    target = HERE/"nine-weighings.txt"
    if "--rebuild" in sys.argv:
        data=("\n".join(rebuild())+"\n").encode()
        assert sha256(data).hexdigest()==EXPECTED, "Different search witness from the original"
        if not target.exists():
            target.write_bytes(data)
        assert target.read_bytes()==data
    raw=target.read_bytes()
    assert sha256(raw).hexdigest()==EXPECTED
    replay(raw.decode().splitlines())
    upper()
    print("All 19,683 single-coin itineraries checked; total reading weight 652; maximum 326.")
