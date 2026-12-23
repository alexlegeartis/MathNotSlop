"""Exact rational sign certificate for the cubic-weight Lupaş string."""
from fractions import Fraction

def characteristic_truncation(lam, degree=300):
    previous, current, total = 0, Fraction(1), Fraction(1)
    for n in range(1, degree):
        previous, current = current, ((3*n*(n-1)-lam)*current - (n-1)*(n-2)*previous) / (3*n*(n+1))
        total += current
    return total

if __name__ == "__main__":
    for a, expected in [(740797923370, 37702), (740797923372, -71723)]:
        trunc = int(10**17 * characteristic_truncation(Fraction(a, 10**11)))
        assert trunc == expected
        print(trunc)

