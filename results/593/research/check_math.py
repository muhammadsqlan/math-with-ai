"""Recompute the finite example with Python's exact rational arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

state = {(1, 9, 10): F(1)}
for _ in range(2):
    after = defaultdict(F)
    for s, mass in state.items():
        for voter, neighbor in product(range(3), repeat=2):
            if voter == neighbor:
                continue
            t = list(s)
            t[voter] = s[neighbor]
            after[tuple(t)] += mass * F(s[voter], 2*sum(s))
    assert sum(after.values()) == 1
    state = after
p2 = sum(p for s, p in state.items() if len(set(s)) == 1 and s[0] != 1)
bound = F(27 - 1, 9**3 - 1)
four_paths = F(1,112) + F(9,1160) + F(3,280) + F(1,76)
assert p2 == four_paths == F(2503,61712) > bound == F(1,28)
assert F(1,20) > bound
print("By two updates:", p2, "  Proposed upper bound:", bound)
print("Eventual lower bound from the first ring:", F(1,20))

# Optional exact eventual value, by first-ring conditioning and the two-opinion recurrence.
def inferior_after_reduction(r, k):
    return F(r**(3-k)-1, r**3-1)

for r in (9, 10):
    h = [inferior_after_reduction(r,k) for k in range(4)]
    assert h[0] == 1 and h[3] == 0
    assert all((r+1)*h[k] == h[k-1]+r*h[k+1] for k in (1,2))

h = inferior_after_reduction
eventual = F(1,20) + F(9,40)*(h(10,2)+h(10,1)) + F(10,40)*(h(9,2)+h(9,1))
assert eventual == F(352,3367)
print("Exact eventual probability from the written appendix:", eventual)
