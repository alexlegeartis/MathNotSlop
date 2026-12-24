#!/usr/bin/env python3
"""Exact integer smoke test for Readdy's three rank-interval statements."""
from math import comb
import sys

def check(n):
    b = {}
    for i in range(1, n + 1):
        v = 1
        for j in range(i, n + 1):
            v = (1 << j) * comb(n, j) * comb(j - 1, i - 1) - v
            assert v > 0
            b[i, j] = v
    maxima = []
    for r in range(n):
        row = [b[i, i+r] for i in range(1, n-r+1)]
        peak = (2*n-2*r+1)//3 - 1
        tie = r == 0 and n % 3 == 2
        for j, (x, y) in enumerate(zip(row, row[1:])):
            assert (y > x) - (x > y) == (1 if j < peak else
                                           0 if j == peak and tie else -1), (n,r,j)
        maxima.append(row[peak])
    assert (maxima[0] > 1) == (n > 1)
    for r, (x,y) in enumerate(zip(maxima,maxima[1:])):
        assert (1 if 2*n-5*r >= 7 else -1) == (y > x) - (x > y), (n,r)
    expected = {(1,1),(2,2)} if n == 2 else {((2*n+5)//5,(4*n+1)//5)}
    assert {p for p,v in b.items() if v == max(maxima)} == expected

if __name__ == "__main__":
    bound = int(sys.argv[1]) if len(sys.argv)>1 else 150
    for n in range(1,bound+1):
        check(n)
    assert (16*comb(6,4)*comb(3,2) - (8*comb(6,3)*comb(2,2)-1)) == 561
    assert (32*comb(6,5)*comb(4,2) - 561) == 591
    print(f"PASS: all three assertions for 1 <= n <= {bound}")
