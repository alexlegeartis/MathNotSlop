from fractions import Fraction as F
from itertools import product
p=[(F(1),F(0),F(0)),(F(1,4),F(3,4),F(0)),(F(1,16),F(3,16),F(12,16))]
w=[F(326,345),F(3,345),F(16,345)]
def prob(x):
    from math import prod
    return sum(wi*prod(pi[i] for i in x) for wi,pi in zip(w,p))
e1=prob((0,))
e2=sum(prob(x) for x in product(range(3),repeat=2) if min(x)==0 and max(x)<=1)
e3=sum(prob(x) for x in product(range(3),repeat=3) if min(x)==0 and max(x)<=1)
assert e1==e2==F(19,20) and e3-e2==F(11,29440)
print(e1,e2,e3,e3-e2)
