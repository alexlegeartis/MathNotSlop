"""Exact existence witnesses for all cyclic Fourier matrices of order 2 to 8.
No dependencies. Run with python3 small.py. An order-one coupling is trivial.
"""
from collections import Counter
from itertools import combinations, permutations
from math import gcd

# Cyclotomic polynomials in ascending degree; probabilities are polynomial
# numerators at a primitive root z=exp(2*pi*i/n), divided by a common denominator.
DATA = {
    2: ([1, 1], 1, {"01": [1]}),
    3: ([1, 1, 1], 1, {"012": [1]}),
    4: ([1, 0, 1], 1, {"0132": [1]}),
    5: ([1, 1, 1, 1, 1], 3, {"02413": [0, 0, -1, -1], "01243": [3, 0, 1, 1]}),
    6: ([1, -1, 1], 4, {"024153": [3], "012543": [1]}),
    7: ([1, 1, 1, 1, 1, 1, 1], 4, {
        "0251364": [-4, 0, -4, -2, -2, -4],
        "0146253": [6, 0, 4, 1, 1, 4],
        "0132465": [2, 0, 0, 1, 1, 0]}),
    8: ([1, 0, 0, 0, 1], 8, {
        "02573164": [1, 2, 0, -2], "01375264": [4], "01237654": [3, -2, 0, 2]}),
}


def orbit(p):
    """Uniform affine translates, dual dilations, reflection, and transposition."""
    n = len(p)
    for a in range(1, n):
        if gcd(a, n) != 1:
            continue
        u = pow(a, -1, n)
        for b in range(n):
            for c in (u, -u):
                for d in range(n):
                    q, inv = [0]*n, [0]*n
                    for i, j in enumerate(p):
                        x, y = (a*i+b) % n, (c*j+d) % n
                        q[x], inv[y] = y, x
                    yield tuple(q)
                    yield tuple(inv)


def determinant_terms(A, B, n):
    """Coefficients of the unnormalized minor, with exponents taken modulo n."""
    h = Counter()
    for P in permutations(B):
        inv = sum(i > j for l, i in enumerate(P) for j in P[l+1:])
        h[sum(i*j for i, j in zip(A, P)) % n] += (-1)**inv
    return h


def divisible(v, phi):
    """Long division by the monic polynomial phi, testing zero remainder."""
    v = list(v)
    while len(v) >= len(phi):
        d = len(v)-len(phi)
        a = v[-1]
        for j, b in enumerate(phi):
            v[d+j] -= a*b
        v.pop()
    return not any(v)


def verify(n):
    phi, denom, row = DATA[n]
    numer = [0]*n
    laws = []
    for s, w in row.items():
        p = tuple(map(int, s))
        assert sorted(p) == list(range(n))
        law = Counter(orbit(p))
        size = sum(law.values())
        assert size == 4*n*n*sum(gcd(a, n) == 1 for a in range(n))
        laws.append((law, w))
        for j, z in enumerate(w):
            numer[j] += z
    numer[0] -= denom
    assert divisible(numer, phi)
    tests = 0
    # Larger minors follow by complementation for both probability laws.
    for k in range(1, n//2+1):
        subsets = list(combinations(range(n), k))
        for A in subsets:
            total = {B: [0]*n for B in subsets}
            for law, w in laws:
                for p, freq in law.items():
                    B = tuple(sorted(p[i] for i in A))
                    for j, z in enumerate(w):
                        total[B][j] += z*freq
            for B in subsets:
                v = [n**k*z for z in total[B]]
                h = determinant_terms(A, B, n)
                for i, hi in h.items():
                    for j, hj in h.items():
                        v[(i-j) % n] -= denom*size*hi*hj
                assert divisible(v, phi), (A, B)
                tests += 1
    print(f"n={n}: {tests} squared-minor identities checked")


if __name__ == "__main__":
    for n in DATA:
        verify(n)
