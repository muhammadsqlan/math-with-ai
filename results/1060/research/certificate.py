"""Replay the reviewed four-weighing result using integer masses and disjoint-reading counts."""
from collections import Counter
from itertools import product
import json

SEEDS = ("OLOR", "LRRL", "LROR", "LRLR", "LORO", "LOLL")
MIRROR = str.maketrans("LR", "RL")
ROWS = SEEDS + tuple(x.translate(MIRROR) for x in SEEDS) + ("OOOO",)
PHASES = ("light", "heavy", "genuine")
MASS = (1, 3, 2)
WEIGHTS = ((1,0,0,0),(1,2,0,0),(0,2,1,0),(0,0,3,0),(0,0,1,2))

def tilt(left, right):
    return "+" if left > right else "-" if left < right else "0"

def itinerary_reading(row, phase):
    reading = []
    for pan in row:
        if pan == "O":
            reading.append("0")
        else:
            left, right = (MASS[phase], 2) if pan == "L" else (2, MASS[phase])
            reading.append(tilt(left, right))
            phase = (phase + 1) % 3
    return "".join(reading)

def check():
    pans = []
    for r in range(4):
        left = [i+1 for i,row in enumerate(ROWS) if row[r]=="L"]
        right = [i+1 for i,row in enumerate(ROWS) if row[r]=="R"]
        assert len(left)==len(right)
        pans.append((left,right))
    records, decoder = [], {}
    for i,row in enumerate(ROWS,1):
        readings = []
        for start in range(3):
            phase, answer = start, []
            for left,right in pans:
                def panmass(coins):
                    return sum(MASS[phase] if c==i else 2 for c in coins)
                answer.append(tilt(panmass(left), panmass(right)))
                if i in left or i in right:
                    phase=(phase+1)%3
            word="".join(answer)
            assert word==itinerary_reading(row,start)
            assert decoder.setdefault(word,i)==i
            readings.append(word)
        records.append(dict(label=i, route=row, readings=readings))
    assert len(decoder)==37 and decoder["0000"]==13
    for row in product("LRO", repeat=4):
        appearances=4-row.count("O")
        words={itinerary_reading(row,phase) for phase in range(3)}
        counts=Counter(4-word.count("0") for word in words)
        assert tuple(counts[i] for i in range(4))==WEIGHTS[appearances]
        if appearances==4:
            z=itinerary_reading(row,2)
            assert z[0]==z[3]=="0" and "0" not in z[1:3]
    possibilities=[]
    for a,b,c,d,e in product(range(15),range(2),range(5),range(9),range(5)):
        if a+b+c+d+e==14 and a+b<=1 and b+c<=4 and c+3*d+e<=24:
            possibilities.append([a,b,c,d,e])
    assert possibilities==[[1,0,4,5,4]]
    assert sum(j*v for j,v in enumerate(possibilities[0]))==39
    return dict(pans=pans, records=records, distinct_readings=len(decoder),
                input_cases=39, itineraries_checked=81, forced_counts_for_14=possibilities[0],
                appearances_for_14=39)

if __name__ == "__main__":
    print(json.dumps(check(),indent=2))
