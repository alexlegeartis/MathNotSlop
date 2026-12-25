from fractions import Fraction as F
a, b = F(438925, 1000000), F(1, 3)
p, q, c = a-b, 1-a-b, a/3
P = [(F(u,2900), F(v,2900))
     for u,v in [(0,0),(119,1008),(989,1008),(1108,0)]]
D = [(0,-1),(-1,1),(1,1),(p,q)]
assert 119**2 + 1008**2 == 1015**2
assert 2*1015 + 870 == 2900
assert max(u*u+v*v for u,v in P) < F(1,4)
assert p+q == F(1,3) and 0 < p < F(1,8) and c > F(1,7)
minimum = None
for k in range(1001):
    t = F(k,1000)
    x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    for j in range(4):
        R = [(x*u-y*v, y*u+x*v) for u,v in P]
        h = [max(nu*u+nv*v for u,v in R) for nu,nv in D]
        g = max(2*h[0]+h[1]+h[2],
                ((p+q)*h[0]+p*h[1]+h[3])/c)
        assert g > F(201,200)
        minimum = g if minimum is None else min(minimum,g)
        x,y = -y,x
assert minimum == F(5134377,5091530)
print("Exact certificate: 4004 checks; minimum grid value",minimum)
