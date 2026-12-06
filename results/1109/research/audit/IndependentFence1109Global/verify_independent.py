import itertools
import math
import random

def chain(n):
    pol = [1]
    for d in range(n):
        pol = [d * (pol[i] if i < len(pol) else 0) + (pol[i-1] if i else 0)
               for i in range(len(pol)+1)]
    return pol

def up(rows, bits):
    cumulative = 0
    nxt = [0]
    for j, old in enumerate(rows, 1):
        cumulative += old
        nxt.append((cumulative << bits) + j*old)
    return nxt

def count_word(word, alphabet):
    last = [1]*alphabet
    for e in word:
        seq = last if e else last[::-1]
        accum = list(itertools.accumulate(seq))
        last = accum if e else accum[::-1]
    return sum(last)

def evaluate(co, t):
    ans = 0
    for c in co[::-1]:
        ans = t*ans+c
    return ans

def polynomial(rows, n, bits):
    p = sum(rows)
    mask = (1<<bits)-1
    co = [0] + [(p>>(i*bits)) & mask for i in range(n)]
    assert p>>(n*bits) == 0
    return co

def check(co, n):
    assert sum(co) == math.factorial(n)
    s = chain(n)
    assert all(co[i]*s[i+1] <= co[i+1]*s[i] for i in range(n))
    trend = [b-a for a,b in zip(co,co[1:]) if a!=b]
    assert all(not (a<0<b) for a,b in zip(trend,trend[1:]))

def from_word(w, bits):
    rows = [1]
    for e in w:
        rows = up(rows, bits) if e else up(rows[::-1],bits)[::-1]
    return rows

direct = 0
for n in range(1,12):
    for w in itertools.product((False,True), repeat=n-1):
        b=math.factorial(n).bit_length()
        co=polynomial(from_word(w,b), n,b)
        check(co,n)
        for t in range(n+1):
            assert evaluate(co,t) == math.factorial(n)*count_word(w,t)
        direct += 1
print(f"direct weak-map identity, every orientation through n=11: {direct}",flush=True)

random.seed(1109)
for run in range(128):
    n=24
    w=[bool(random.getrandbits(1)) for _ in range(n-1)]
    b=math.factorial(n).bit_length()
    co=polynomial(from_word(w,b),n,b)
    check(co,n)
    for t in range(n+1):
        assert evaluate(co,t) == math.factorial(n)*count_word(w,t)
print("direct weak-map identity, deterministic sample at n=24: 128",flush=True)
