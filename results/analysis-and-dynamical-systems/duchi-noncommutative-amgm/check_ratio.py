"""Exact integer walk recurrence for the twelve-projection example."""
from fractions import Fraction
from math import factorial

d = 6
n = 2*d
V = [0]
for k in range(1, n+1):
    v = [1]*k
    for _ in range(n-1):
        v = [2*v[i] + (v[i-1] if i else 0) +
             (v[i+1] if i+1 < k else 0) for i in range(k)]
    V.append(sum(v))
T = [0, V[1]] + [V[k]-2*V[k-1]+V[k-2] for k in range(2,n+1)]
assert T[1:] == [2048,350198,1434964,1340036,687008,269140,85008,21252,4048,552,48,2]
def falling(a, k):
    return factorial(a)//factorial(a-k)
total = n*T[1] + sum(falling(d,k//2)*falling(d,(k+1)//2)*T[k]
                     for k in range(2,n+1))
distinct = 2*factorial(d)**2
ratio = Fraction(total*factorial(n), distinct*n**n)
assert total == 15_613_725_624 and distinct == 1_036_800
assert ratio == Fraction(50094036377,61917364224) < 1
print(total, distinct, ratio)
