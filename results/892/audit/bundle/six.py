from collections import Counter
from itertools import product

values = [(2, 0, 1)] * 3 + [(0, 2, 1)] * 3
all_scores, fair_scores = Counter(), Counter()
for owners in product(range(3), repeat=6):
    bundles = [[g for g, owner in enumerate(owners) if owner == j] for j in range(3)]
    views = [[sum(values[g][i] for g in bundle) for bundle in bundles] for i in range(3)]
    score = sum(views[i][i] for i in range(3))
    all_scores[score] += 1
    if all(views[i][j] - max((values[g][i] for g in bundles[j]), default=0) <= views[i][i]
           for i in range(3) for j in range(3)):
        fair_scores[score] += 1

assert (sum(all_scores.values()), max(all_scores)) == (729, 12)
assert sorted(fair_scores.items()) == [(6, 54), (7, 36), (8, 63), (9, 18), (10, 15)]
print('Six-good exhaustive count:', sum(fair_scores.values()), 'EF1 among 729.')
print('EF1 welfare histogram:', sorted(fair_scores.items()))
