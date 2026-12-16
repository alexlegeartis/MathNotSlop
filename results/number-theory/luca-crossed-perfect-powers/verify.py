#!/usr/bin/env python3
"""Exact finite check for the odd crossed-power sum square, 5 <= x < y <= 65."""
from math import gcd, isqrt

pairs = tested = 0
for x in range(5, 66, 2):
    for y in range(x + 2, 66, 2):
        pairs += 1
        if gcd(x, y) != 1:
            continue
        tested += 1
        v = x**y + y**x
        if isqrt(v)**2 == v:
            raise RuntimeError(f"Unexpected square: {x=} {y=} {v=}")
if (pairs, tested) != (465, 383):
    raise RuntimeError(f"Unexpected coverage: {pairs=} {tested=}")
print("465 pairs; 383 coprime pairs; no squares.")
