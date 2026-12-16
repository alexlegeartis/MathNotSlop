#!/usr/bin/env python3
"""Integer replay for the two small tables and the isogeny lifts."""
from itertools import product


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, n):
    return tuple(n * x for x in a)


def mul(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i+j] += a[i] * b[j]
    # theta^3 = -theta^2 + 2 theta + 1
    for i in (4, 3):
        c[i-1] -= c[i]
        c[i-2] += 2 * c[i]
        c[i-3] += c[i]
    return tuple(c[:3])


def mod(a, p):
    return tuple(x % p for x in a)


one, theta, theta1 = (1, 0, 0), (0, 1, 0), (1, 1, 0)
unit_squares_mod4 = {mod(mul(a, a), 4) for a in product(range(2), repeat=3) if any(a)}
assert unit_squares_mod4 == {(1,0,0), (0,0,1), (3,3,3), (0,3,1),
                             (2,1,0), (1,2,1), (1,3,2)}
units = {mod(scale(mul(theta if i else one, theta1 if j else one), s), 4)
         for i, j, s in product((0, 1), (0, 1), (1, -1))}
assert len(units) == 8 and units & unit_squares_mod4 == {one}
print("2-adic unit squares modulo 4:", sorted(unit_squares_mod4))
print("Unit representatives surviving modulo 4:", sorted(units & unit_squares_mod4))

# E' in coordinates z and v=w/2, exact good-prime reductions.
for p, want in [(13, 18), (29, 36)]:
    a, b, c = (-35 * pow(4, -1, p)) % p, 30 % p, -44 % p
    assert not any((x**3 + a*x*x + b*x + c) % p == 0 and
                   (3*x*x + 2*a*x + b) % p == 0 for x in range(p))
    points = {(x, y) for x, y in product(range(p), repeat=2)
              if (y*y - x**3 - a*x*x - b*x - c) % p == 0}
    assert len(points) + 1 == want
    print(f"E' reduction modulo {p}: {want} points")
    roots = {x for x in range(p) if
             (3*x**4 + 4*a*x**3 + 6*b*x*x + 12*c*x + 4*a*c - b*b) % p == 0}
    killed3 = sum(x in roots for x, y in points) + 1
    if p == 13:
        assert roots == {1, 3, 5, 7} and killed3 == 9
    else:
        assert roots == {5, 22} and killed3 == 3
    print(f"At {p} the 3-division roots are {sorted(roots)} and |E'[3]|={killed3}.")

# Lift of (5,7) on Morton's 3-isogeny, after clearing denominators.
X, Y = (2, 1, 0), (0, 3, 2)
X2, X3 = mul(X, X), mul(mul(X, X), X)
u = add(X, scale(one, -1))
d = add(add(X3, scale(X2, -3)), add(scale(X, 4), scale(one, -4)))
assert mul(Y, Y) == add(add(scale(X3, 4), scale(X2, -11)), scale(X, 8))
assert add(add(X3, scale(X, -4)), scale(one, 4)) == scale(mul(u, u), 5)
assert mul(Y, d) == scale(mul(mul(u, u), u), 7)
print("Morton's lift of (5,7): verified in Z[theta].")
print("PASS")
