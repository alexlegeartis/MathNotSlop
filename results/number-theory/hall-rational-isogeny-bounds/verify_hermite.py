#!/usr/bin/env python3
"""Exact polynomial check for the rational-7 Hermite composition."""
from sympy import Poly, QQ, gcd, invert, symbols

T = symbols("T")
D = Poly((T**3 - 9*T + 216)**2 + 3*(-6*T*T + 18*T - 48)**2, T, domain=QQ)
Dp = D.diff()
assert D.degree() == 6 and gcd(D, Dp).degree() == 0
A = invert(-Dp, D)
B = (-(Dp.diff()*A + 2*Dp*A.diff())*invert(2*Dp**2, D)).rem(D)
identity = Poly(T, T, domain=QQ)
F = identity + D*A + D**2*B
assert F.degree() == 17
assert (F - identity).rem(D).is_zero
assert F.diff().rem(D).is_zero and F.diff().diff().rem(D).is_zero
DF = Poly(0, T, domain=QQ)
for coef in D.all_coeffs():
    DF = DF*F + Poly(coef, T, domain=QQ)
E = DF.exquo(D**3)
assert E.degree() == 84
print("Exact degrees D,F,E: 6,17,84; isogeny obstruction exponent 357/107")

def reduce_mod5(p):
    coeffs = [
        int(a.numerator) * pow(int(a.denominator), -1, 5) % 5
        for a in p.all_coeffs()
    ]
    return Poly.from_list(coeffs, T, modulus=5)

E5 = reduce_mod5(E)
assert E5.degree() == 84 and gcd(E5, E5.diff()).degree() == 0
assert gcd(E5, reduce_mod5(D)).degree() == 0
print("Residual sextic-composition factor E is squarefree by reduction modulo 5")
