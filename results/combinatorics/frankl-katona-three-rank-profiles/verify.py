from itertools import combinations
from math import comb

N = 11
FULL = (1 << N) - 1
def mask(t):
    return sum(1 << x for x in t)
def indices(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

L = sorted(combinations(range(N), 4), key=lambda t: (sum(t), t))
U = list(map(mask, L))
T = list(map(mask, combinations(range(N), 3)))
tbit = {t: 1 << i for i, t in enumerate(T)}
ALL = (1 << len(U)) - 1
leq = lambda x, y: all(a <= b for a, b in zip(x, y))
down = [mask(j for j, t in enumerate(L) if leq(t, s)) for s in L]
up = [mask(j for j, t in enumerate(L) if leq(s, t)) for s in L]
shadow = [sum(tbit[u ^ (1 << x)] for x in s) for s, u in zip(L, U)]

# A pair covering 7 or 8 points rules out every 4-set containing
# its complement; its corresponding upward closure is also excluded.
comps = [[FULL ^ (u | v) if (u | v).bit_count() >= 7 else 0
          for v in U] for u in U]
exclude = {}
for q in range(1 << N):
    if q.bit_count() in (3, 4):
        z = 0
        for i, u in enumerate(U):
            if (u & q) == q:
                z |= up[i]
        exclude[q] = z

def kk_shadow(m):
    x, j = 0, 4
    while m:
        h = j
        while comb(h + 1, j) <= m:
            h += 1
        x += comb(h, j - 1)
        m -= comb(h, j)
        j -= 1
    return x

kk = [kk_shadow(m) for m in range(211)]
nodes = pruned = 0
def verify(A, E, R, P):
    global nodes, pruned
    nodes += 1
    a, r, p = A.bit_count(), R.bit_count(), P.bit_count()
    assert 31 * a - 42 * (r + p) <= 0
    W = ALL & ~(A | E)
    hi = min(210, a + W.bit_count())   # Frankl's 3-wise EKR theorem
    if all(31 * m <= 42 * (max(r, kk[m]) + p)
           for m in range(a + 1, hi + 1)):
        pruned += 1
        return
    def balance(i):
        d, u = (down[i] & W).bit_count(), (up[i] & W).bit_count()
        return 50 * min(d, u) + d + u
    j = max(indices(W), key=balance)
    B = A | down[j]
    E1, R1, P1 = E, R, P
    for i in indices(B ^ A):
        R1 |= shadow[i]
        for h in indices(A | ((B ^ A) & ((1 << i) - 1))):
            q = comps[i][h]
            if q:
                E1 |= exclude[q]
                P1 |= tbit.get(q, 0)
    if not B & E1 and B.bit_count() <= 210:
        verify(B, E1, R1, P1)
    verify(A, E | up[j], R, P)

verify(0, 0, 0, 0)
assert nodes == 223 and pruned == 112, (nodes, pruned)
A = mask((0, 1))
B = list(range(2, 11))
witness = [A] + [mask((a, *t)) for a in range(2) for t in combinations(B, 2)] \
          + list(map(mask, combinations(B, 4)))
for x, y in combinations(witness, 2):
    assert (x & y) not in (x, y)
for x, y, z in combinations(witness, 3):
    assert x | y | z != FULL
assert sum({2: 42, 3: 42, 4: 31}[x.bit_count()] for x in witness) == 6972
print(f"Verified: {nodes} nodes, {pruned} bound leaves; 6972 > 6930.")
