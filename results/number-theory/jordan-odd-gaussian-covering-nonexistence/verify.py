"""Optional independent arithmetic check for Jordan's Gaussian problem.

The Lean proof computes its own bounds. This version uses ordinary trial
division instead of the gcd test in Jordan/Certificate.lean.
"""
from fractions import Fraction
from math import gcd, isqrt


def slots(q):
    """Prime ideals at norm q = 4n + 1, up to the finite cutoff."""
    for p in range(3, isqrt(q) + 1, 2):
        if q % p == 0:
            return int(q == p * p and p % 4 == 3)
    return 2


def up(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def check():
    scale = 10**11
    first = second = scale
    cost = 0
    d = [0] * 45
    d[1] = scale
    for n in range(1, 9241):
        q = 4 * n + 1
        for _ in range(slots(q)):
            if n <= 45:
                correction = sum((n - w) * d[w] for w in range(1, n))
                cost += up(first + correction - n * scale, 3 * n)
                first += up(first, 3 * n)
                new = [0] * 45
                for w in range(1, 45):
                    new[w] += up(d[w] * (3 * q - 4), 3 * q)
                    for j in range(2, 44 // w + 1):
                        new[j * w] += up(16 * n * d[w], 3 * q**j)
                d = new
            else:
                cost += up(second, 12 * n * n)
            second += up(second * (6 * n + 1), 6 * n * n)
        if n == 45:
            assert (second, cost) == (13127481578617, 55807713556)
            print("n = 45, scaled (P, S)", (second, cost))
    assert (second, cost) == (203195951958855, 85774731114)
    print("n = 9240, scaled (P, S)", (second, cost))
    period = sum(2 for i in range(1, 1156) if gcd(4 * i + 1, 1155) == 1)
    assert period == 960 and 6 * period <= 5 * 1155
    total = Fraction(cost, scale) + Fraction(9 * second, 4 * 40000 * scale)
    assert total < Fraction(973, 1000)
    print("period slots", period)
    print("total bound", total)


if __name__ == "__main__":
    check()
