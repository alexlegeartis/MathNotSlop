from collections import Counter, defaultdict
from itertools import combinations

g = (5, 8, 3, 10, 7, 1, 4, 9, 6, 2)

def std(seq):
    rank = {x: i + 1 for i, x in enumerate(sorted(seq))}
    return tuple(rank[x] for x in seq)

def pinned(u):
    return {std(u[:2] + tail)
            for k in range(len(u)-1)
            for tail in combinations(u[2:], k)}

mu = {}
rank_counts = defaultdict(Counter)
for u in sorted(pinned(g), key=lambda u: (len(u), u)):
    if len(u) == 2:
        assert u == (1, 2)
        mu[u] = 1
    else:
        mu[u] = -sum(mu[v] for v in pinned(u) if v != u)
    rank_counts[len(u)][mu[u]] += 1

assert tuple(dict(rank_counts[r]) for r in range(2,11)) == (
    {1:1}, {-1:3}, {0:4,1:6}, {0:18,-1:14}, {0:23,1:36},
    {0:10,-1:45}, {0:3,1:25}, {-1:8}, {2:1})
assert len(mu) == 197 and mu[g] == 2
print("PASS: 197 anchored patterns; mu = 2")
