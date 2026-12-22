"""Exact finite arithmetic for the eleven-gon in note.tex."""
from fractions import Fraction as Q
from math import factorial

word = "AABACBCAABB"
assert tuple(word.count(a) for a in "ABC") == (5, 4, 2)
p = []
a = b = c = 0
for letter in word:
    p.append((2*a - 5*c, 2*b - 4*c, (-1)**c))
    a += letter == "A"
    b += letter == "B"
    c += letter == "C"
assert p == [(0, 0, 1), (2, 0, 1), (4, 0, 1), (4, 2, 1), (6, 2, 1),
             (1, -2, -1), (1, 0, -1), (-4, -4, 1), (-2, -4, 1),
             (0, -4, 1), (0, -2, 1)]
hist = [0]*11
for i in range(11):
    for j in range(11):
        if word[i] == "A" and word[j] == "B":
            hist[(i - j) % 11] += 1
assert hist == [0, 2, 3, 2, 1, 2, 2, 1, 1, 4, 2] and hist[2] - hist[9] == -1

x, y = Q(91502145, 10**8), Q(13217610, 10**8)
E = Q(3**25, factorial(25))
F = [Q(0), Q(0)]
J = [[Q(0), Q(0)] for _ in range(2)]
jerr = [Q(0), Q(0)]
for u, v, s in p:
    t = (u*x + v*y)/2
    assert abs(t) < 3
    ct = sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(13))
    st = sum((-1)**k*t**(2*k+1)/factorial(2*k+1) for k in range(12))
    F[0] += s*ct
    F[1] += s*st
    for j, k in enumerate((Q(u, 2), Q(v, 2))):
        J[0][j] -= s*k*st
        J[1][j] += s*k*ct
        jerr[j] += abs(k)*E

def inside(val, err, lo, hi, scale):
    assert Q(lo, scale) < val - err <= val + err < Q(hi, scale)

for f, (l, h) in zip(F, [(18, 19), (16, 17)]):
    inside(f, 11*E, l, h, 10**10)

B = [[Q(-228, 100), Q(424, 100)], [Q(286, 100), Q(-564, 100)]]
D = [[(-157, -156), (-119, -118)], [(315, 316), (236, 237)]]
for i in range(2):
    for j in range(2):
        v = (i == j) - sum(B[i][k]*J[k][j] for k in range(2))
        e = sum(abs(b)*jerr[j] for b in B[i])
        inside(v, e, *D[i][j], 10**4)

hess = sum(Q((abs(u)+abs(v))**2, 4) for u, v, _ in p)
bnorm = max(sum(map(abs, row)) for row in B)
r = Q(1, 10**6)
assert hess == Q(125, 2) and bnorm == Q(17, 2)
assert B[0][0]*B[1][1] - B[0][1]*B[1][0] == Q(7328, 10**4)
assert Q(553, 10**4) + bnorm*hess*r < Q(1, 10)
assert bnorm*Q(19, 10**10) < Q(1, 10**7)
zlo = Q("3.14159") - (5*(x+r)+4*(y+r))/2
zhi = Q("3.14160") - (5*(x-r)+4*(y-r))/2
assert Q(".13") < y-r < y+r < Q(".14") < Q(".58") < zlo < zhi
assert zhi < Q(".60") < Q(".91") < x-r < x+r < Q(".92")
print("PASS: cyclic differences, Taylor enclosures, contraction, turn bounds")
