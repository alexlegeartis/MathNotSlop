from fractions import Fraction as Q
one = Q(1)
A = [(Q(99,100),Q(3,10)),(Q(1,100),Q(100))]
B = [(Q(99,200),Q(3,100)),(Q(99,200),Q(57,100)),(Q(1,100),Q(100))]
def enclosing(model, l, h):
    assert sum(p for p,m in model)==1
    assert sum(p*m for p,m in model)==Q(1297,1000)
    L=lambda z:sum(p/(1+m*z) for p,m in model)
    a=L(one)
    f=lambda s:L(2*(1-s))-s
    assert f(l)>0>f(h)
    assert l>Q(1,2) and a+l>1
    dmin=a*l*(2*l-1)/(a+h-1)
    dmax=a*h*(2*h-1)/(a+l-1)
    assert 0<dmin<dmax<l
    return dmin,dmax
a=enclosing(A,Q(980773,10**6),Q(980774,10**6))
b=enclosing(B,Q(981073,10**6),Q(981074,10**6))
assert a[0]>Q(9674,10000)>Q(967,1000)>b[1]
assert a[0]>Q(9674804,10**7) and a[1]<Q(9674848,10**7)
assert b[0]>Q(9669263,10**7) and b[1]<Q(9669307,10**7)
print("exact rational GI/M/2 counterexample verified")
