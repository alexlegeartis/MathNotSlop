from fractions import Fraction as F
S=10**12
def expB(x):
    assert 0<=x<=5
    n,d=x.numerator,x.denominator
    l=h=L=H=S
    for k in range(1,21):
        l=l*n//(d*k)
        h=(h*n+d*k-1)//(d*k)
        L+=l;H+=h
    H+=2*((h*n+21*d-1)//(21*d))
    return F(L,S),F(H,S)
_,v=expB(F(15,4));A=F(15,4)*(v-1)/(v+1)-2
assert A**3<4
l,h=expB(F(7,2));M=(F(7,2)*(l-1)/(l+1)-2)/((h+1/l)/2+1)
assert M>F(73,1000)
mx=F(0)
for i in range(375,500):
    sl,sh=F(i,100),F(i+1,100)
    l,h=expB(sl);den=(l+1/h)/2+1
    _,vh=expB(sh);A=sh*(vh-1)/(vh+1)-2
    for j in range(100):
        B=A-F(2*j,300); assert B>0
        _,E=expB(F(j+1,100)*B*B/6)
        upper=B*E/den;assert upper<F(73,1000)
        mx=max(mx,upper)
for z,c in [(F(7,2),F(2)),(F(1),F(1,5)/F(119,100)),(F(3,2),F(3,10)/F(24,25)),(F(2),F(2,5)/F(3,4))]:
    l,_=expB(z);assert c/l<F(73,1000)
def th(x):
    l,h=expB(2*x);return (l-1)/(l+1),(h-1)/(h+1)
x,y=F(1717920,1000000),F(1717921,1000000)
l,h=th(x);assert 3*l+x*(1-3*h*h)>0
l,h=th(y); assert 3*h+y*(1-3*l*l)<0
l=th(x)[0];h=th(y)[1]
vl=(x*l-1)*(1-h*h);vh=(y*h-1)*(1-l*l)
assert F(135448341,10000000)<1/vh<1/vl<F(135448850,10000000)
R=F(16,15)**40; W=F(16,15)**70;p,q=20,35
D=(p*p*4*R/(R+1)**2-q*q*4*W/(W+1)**2)/55+(p*(R-1)/(R+1)-q*(W-1)/(W+1))**2/55**2-1
assert D>F(4693,100000)
print('12500 rational mesh boxes, all endpoint and tail inequalities passed.')
print('largest grid upper',float(mx),'D0 bracket',float(1/vh),float(1/vl),'counterexample curvature',float(D))
