"""Exact finite checks for the fixed rank-five Ewald extraction example."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm

a = (2, 2, 3, 3, 4, 5)
assert sum(a) == 19 and gcd(*a) == 1
start, end = Q(1, 10), Q(1, 2)
knots = sorted({start, end} | {
    Q(k, aj) for aj in a for k in range(aj + 1)
    if start <= Q(k, aj) <= end
})
assert knots == [Q(1, 10), Q(1, 5), Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2)]

def distance(x):
    r = x % 1
    return min(r, 1-r)

values = [sum(distance(aj*t) for aj in a) for t in knots]
assert values == [Q(19, 10), Q(9, 5), Q(7, 4), Q(4, 3), Q(6, 5), Q(3, 2)]
lift = (1, 1, 1, 1, 2, 2)
assert sum(abs(zi-Q(2, 5)*ai) for zi, ai in zip(lift, a)) == Q(6, 5)

# Columns of the quotient map in the displayed basis.
Vi = ((3, 2, 3, 4, 5), (0, 1, 0, 0, 0), (-2, -2, -3, -4, -5),
      (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1))
def project(z):
    return tuple(sum(zi*vi[j] for zi, vi in zip(z, Vi)) for j in range(5))

assert project(a) == (0, 0, 0, 0, 0)
assert project((1, 0, 1, 0, 0, 0)) == (1, 0, 0, 0, 0)
assert project(lift) == (1, 1, 1, 2, 2)

facets = set()
heights = [0]*6
released = []
for j, aj in enumerate(a):
    others = [i for i in range(6) if i != j]
    n = 0
    for signs in product((-1, 1), repeat=5):
        s = sum(a[i]*sign for i, sign in zip(others, signs))
        assert abs(s) != aj
        if abs(s) > aj:
            continue
        y = [Q(0)]*6
        for i, sign in zip(others, signs):
            y[i] = Q(sign)
        y[j] = Q(-s, aj)
        assert sum(yi*ai for yi, ai in zip(y, a)) == 0
        h = aj//gcd(aj, abs(s))
        assert h == lcm(*(yi.denominator for yi in y))
        assert tuple(y) not in facets
        facets.add(tuple(y))
        heights[h] += 1
        n += 1
    released.append(n)
assert released == [6, 6, 10, 10, 10, 18]
assert len(facets) == 60
assert heights[1:] == [8, 12, 16, 10, 14]
assert (1, 1, -1, -1, 1, Q(-2, 5)) in facets
print("knots:", " ".join(f"{t}:{ft}" for t, ft in zip(knots, values)))
print("primitive heights 1..5:", *heights[1:])
print("polar vertices:", len(facets), "| by released coordinate:", *released)
print("first basis dilation: 6/5 (witness checked; lower bound in text)")
