"""Exact rational comparisons used in the angle constraints."""
from fractions import Fraction as Q
a,b=Q(169,250),Q(913,1000)
for t,u,v in [(a,Q(499,1000),Q(1158,1000)),(b,Q(373,1000),Q(1287,1000))]:
    assert t*t*(1-t*t)<u*u
    assert (1+2*t)**3*(3-2*t)/16<v*v
    assert u+v<Q(1661,1000)
x=Q(187,252)
assert x-x**3/6+x**5/120<a
x=Q(1727,1500)
assert x-x**3/6+x**5/120-x**7/5040>b
assert 7>16*Q(661,1000)**2
print("Nine exact rational comparisons passed.")
