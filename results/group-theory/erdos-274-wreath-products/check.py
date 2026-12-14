"""Arithmetic in Lemma 3, Theorem 1 and Corollary 4. Standard library only."""
from fractions import Fraction as F
from math import factorial

def prime_set(n):
    result = set()
    for d in range(2, n + 1):
        if n % d == 0:
            result.add(d)
            while n % d == 0:
                n //= d
    return result

def main():
    total = F(5, 4)**5 * (1 + F(60, 59**2)) - 2
    tail = F(5, 2)**5 * (1 + F(540, 51**2)) / 3**8
    bound = F(1, 2) + F(2, 9) + F(25, 4*36)*F(9, 8) + F(2, 50)
    assert total < F(9, 8)
    assert tail < F(1, 50)
    assert bound == F(27577, 28800) < 1
    print("total:", total, "tail majorant:", tail, "index bound:", bound)
    rows = [
        ("A5", 60, {2, 3, 5}, 4, 4),
        ("PSL2(7)", 168, {2, 3, 7}, 4, 4),
        ("A6", 360, {2, 3, 5}, 4, 4),
        ("A7", 2520, {2, 3, 5, 7}, 4, 5),
        ("A8", 20160, {2, 3, 5, 7}, 4, 5),
        ("M11", 7920, {2, 3, 5, 11}, 5, 5),
    ]
    for name, order, primes, sym, pgroup in rows:
        assert prime_set(order) == primes
        assert len(primes | prime_set(factorial(8))) == sym <= 5
        assert len(primes) + 1 == pgroup <= 5
        print(name, sorted(primes), sym, pgroup)

if __name__ == "__main__":
    main()

