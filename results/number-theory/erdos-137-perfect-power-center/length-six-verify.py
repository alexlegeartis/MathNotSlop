#!/usr/bin/env python3
"""Exact verifier for the Pell restriction in Erdős #137 at width six.

An input from the proof is that any powerful block starts at 0<n<2**150
and n mod 30 lies in 0,10,15,25 with the two forced valuations.
Only the Python standard library is used. No network or external data.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from math import gcd, isqrt

C = tuple(d for d in range(1, 31) if 30 % d == 0)
UNIT = {2: (3, 2), 3: (2, 1), 5: (9, 4), 6: (5, 2),
        10: (19, 6), 15: (4, 1), 30: (11, 2)}
CAP = 2**150
STATS = Counter()
candidates = set()

for i, j in combinations(range(6), 2):
    for c in C:
        # Equal kernels: (z_j - z_i)(z_j + z_i)=(j-i)/c.
        for difference in range(1, 6):
            if (j-i) % (c*difference):
                continue
            s = (j-i) // (c*difference)
            if s > difference and (s-difference) % 2 == 0:
                x = (s-difference)//2
                n = c*x*x-i
                assert n <= 0 or n in (1, 4)
                assert n <= 0 or n % 5 != 0
                STATS["equal_pairs"] += 1
    for c, d in permutations(C, 2):
        STATS["distinct_lanes"] += 1
        h = gcd(c, d)
        D = c*d//(h*h)
        M = d*(j-i)
        a, b = UNIT[D]
        assert a*a-D*b*b == 1 and a > 1 and b > 0

        # Unique representatives satisfy 0 <= y < b sqrt(M).
        ymax = isqrt((CAP+i-1)*h*h//c)
        for y0 in range(isqrt(b*b*M-1) + 1):
            x0 = isqrt(M + D*y0*y0)
            if x0*x0 != M + D*y0*y0:
                continue
            STATS["canonical_seeds"] += 1
            x, y = x0, y0
            while y <= ymax:
                STATS["pell_steps"] += 1
                if x % d == 0 and y % h == 0:
                    STATS["integral_xy"] += 1
                    n = c*(y//h)**2 - i
                    assert d*(x//d)**2 == n+j
                    if 0 < n < CAP and n % 30 in (0, 10, 15, 25):
                        e5, e3 = (0, 3) if n % 3 == 0 else (5, 2)
                        if (n+e5) % 25 and (n+e3) % 9:
                            assert (n+e5)%5 == (n+e3)%3 == 0
                            STATS["accepted_steps"] += 1
                            candidates.add(n)
                x, y = a*x + D*b*y, b*x + a*y

def is_prime(p):
    return p >= 2 and all(p % q != 0 for q in range(2, isqrt(p) + 1))

P = [p for p in range(7, 3302) if is_prime(p)]
witnesses = {}
for n in sorted(candidates):
    # Since p >= 7 > 5, at most one factor can be divisible by p.
    for p in P:
        for i in range(6):
            if (n+i) % p == 0 and (n+i) % (p*p):
                witnesses[n] = p, i
                break
        if n in witnesses:
            break
    assert n in witnesses, f"unresolved start {n}"

payload = "".join(f"{n} {p} {i}\n" for n, (p,i) in witnesses.items()).encode("ascii")
print(dict(STATS))
print("distinct starts:", len(witnesses))
print("largest witness prime:", max(p for p, i in witnesses.values()))
print("largest start:", max(witnesses))
print("SHA256, sorted lines 'n p i':", sha256(payload).hexdigest())
assert len(witnesses) == 444 and max(p for p, i in witnesses.values()) == 3301
assert sha256(payload).hexdigest() == "950c0faf5084479b4cde7b55f32d45434edef5e2e5091b643214df9776e669be"
