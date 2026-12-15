"""Independent Python 3 certificate checker. Run: python3 check.py
A bit at position m represents the set of singletons encoded by m.
The k-th bit of m is 1 exactly when sites[k] is occupied.
"""
from pathlib import Path

sites = [x for x in range(25) if x not in (0, 12)]
n = len(sites)
universe = (1 << (1 << n)) - 1

# by_size[k] has precisely the masks with k ones.
by_size = [1] + [0] * n
for i in range(n):
    for k in range(i + 1, 0, -1):
        by_size[k] |= by_size[k - 1] << (1 << i)

# contains[v] has precisely the masks containing vertex v.
contains = {}
for i, v in enumerate(sites):
    block = 1 << i
    bits = ((1 << block) - 1) << block
    for j in range(i + 1, n):
        bits |= bits << (1 << j)
    contains[v] = bits

# Work backwards from a demand of one at the origin.
solved = [0] * 16
lines = Path(__file__).with_name("traces.txt").read_text().splitlines()
for ln, line in enumerate(lines, 1):
    a = list(map(int, line.split()))
    if len(a) % 2 or not all(0 <= v < 25 for v in a):
        raise ValueError(ln)
    need = [1] + [0] * 24
    for j in range(len(a) - 2, -1, -2):
        v, w = a[j:j + 2]
        if w not in (5 * (v // 5) + (v + 1) % 5, 5 * (v // 5) + (v - 1) % 5,
                     (v + 5) % 25, (v - 5) % 25):
            raise ValueError(ln)
        need[w] = max(need[w] - 1, 0)
        need[v] += 2
    if need[0] or need[12] > 15 or any(need[v] > 1 for v in sites):
        raise ValueError(ln)
    ok = universe
    for v in sites:
        if need[v]:
            ok &= contains[v]
    solved[need[12]] |= ok

covered = total = 0
for h in range(16):
    covered |= solved[h]
    if h >= 3 and h % 2 == 1:
        required = by_size[24 - h]
        if required & ~covered:
            raise ValueError("missing witness for H = " + str(h))
        total += bin(required).count("1")
if total != 3913703:
    raise ValueError(total)
print("Verified", total, "configurations with", len(lines), "traces.")

