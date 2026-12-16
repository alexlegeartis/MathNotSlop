"""Exact affine exceptional fibers, trace formulas, and repeated-root certificate."""
from sympy import QQ, Poly, Rational as R, discriminant, rem, symbols

c, t, x, y, a, b, s = symbols("c t x y a b s")
tau = (t**6+t**5+(11*c+3)*t**4+(18*c+11)*t**3
       +(19*c*c+19*c+44)*t*t+(17*c*c-24*c+36)*t
       +9*c**3+40*c*c+28*c+32)
Q = (4194304*c**11+32505856*c**10+109051904*c**9+223084544*c**8
     +336658432*c**7+402464768*c**6+379029504*c**5+299949056*c**4
     +211327744*c**3+120117312*c**2+62799428*c+28629151)
assert Poly(discriminant(tau,t)+2**16*(3*c+4)**2*Q,c).is_zero
assert Poly(Q,c).LC() == 2**22
assert [int(Q.subs(c,j))%5 for j in range(5)] == [1,3,2,3,1]
F = x**6+8*x**5+22*x**4+22*x**3+5*x*x+6*x+1
assert discriminant(F,x) == 2**12*3701
assert Poly(F,x,modulus=3).is_irreducible
F5 = x**5-x**4+x**3-2*x*x-2*x-1
assert Poly(F-(x-1)*F5,x,modulus=5).is_zero
assert Poly(F5,x,modulus=5).is_irreducible
G = [
 (R(-2), t+1, t**3+t*t-10*t-8, t*t-t-8, 1, 3),
 (R(-4,3), (t+1)**2, 9*t**4-9*t**3-96*t*t+84*t+400, 1, 9, 13),
 (R(-16,9), 3*t+7, 27*t**5-36*t**4-363*t**3+280*t*t+1244*t+672, 1, 81, 11),
 (R(-64,9), 3*t-10, 27*t**5+117*t**4-1641*t**3-8629*t*t-5282*t+11184, 1, 81, 5),
]
for C,f,h,k,den,p in G:
    assert Poly(den*tau.subs(c,C)-f*h*k,t).is_zero
    g = Poly(h,t,modulus=p)
    assert g.degree() == Poly(h,t).degree() and g.is_irreducible
assert 5**2<33<6**2
r = Poly(rem(tau,t*t-a*t-b,t),t)
r1 = (19*a+17)*c*c+(11*a**3+18*a*a+22*a*b+19*a+18*b-24)*c+a**5+a**4+4*a**3*b+3*a**3+3*a*a*b+11*a*a+3*a*b*b+6*a*b+44*a+b*b+11*b+36
r0 = 9*c**3+(19*b+40)*c*c+(11*a*a*b+18*a*b+11*b*b+19*b+28)*c+a**4*b+a**3*b+3*a*a*b*b+3*a*a*b+2*a*b*b+11*a*b+b**3+3*b*b+44*b+32
assert Poly(r.nth(1)-r1,a,b,c).is_zero
assert Poly(r.nth(0)-r0,a,b,c).is_zero
P0 = -9-24*x-95*x*x-104*x**3-46*x**4-10*x**5-x**6
P1 = -9+3*x+6*x*x+x**3
Tn = -3*x**3-16*x*x-19*x+3*y+3
Td = 4*x*(x+3)
for d,X,Y,C,T in [
 (33,-2+s/3,R(17,3)-10*s/9,R(-2),(1-s)/2),
 (-87,-R(1,2)+s/6,-R(22,3)-5*s/9,R(-4,3),-1),
]:
    def vanishes(h):
        return Poly(rem(h.subs({x:X,y:Y}),s*s-d,s),s,domain=QQ).is_zero
    assert vanishes(y*y-F)
    assert vanishes(P0+P1*y-8*C*x*x*(x+3)**2)
    assert vanishes(Tn-T*Td)
# The published inverse map on t != -1 gives genuine points on C, with
# the correct c and t. Check the identities modulo the trace sextic.
Xden = 4*(t+1)
Yden = 32*(t+1)**3
Xnum = -(3*t*t+9*t+3*c+10)
Ynum = (12*t**6+48*t**5+(24*c+65)*t**4+(72*c-6)*t**3
         +(12*c*c+122*c-23)*t*t+(24*c*c+130*c+72)*t
         +21*c*c+80*c+76)
def homogenized(P,U,V,degree):
    return sum(v*U**k[0]*V**(degree-k[0]) for k,v in Poly(P,x).terms())
assert Poly(rem(2**2*Ynum**2-homogenized(F,Xnum,Xden,6),tau,t),t,c).is_zero
cl = homogenized(P0,Xnum,Xden,6)+2*Ynum*homogenized(P1,Xnum,Xden,3)-8*c*Xnum**2*(Xnum+3*Xden)**2*Xden**2
assert Poly(rem(cl,tau,t),t,c).is_zero
tl = homogenized(-3*x**3-16*x*x-19*x+3,Xnum,Xden,3)+6*Ynum-4*t*Xnum*(Xnum+3*Xden)*Xden
assert Poly(rem(tl,tau,t),t,c).is_zero
print("Repeated and rational trace fibers, known pairs, and affine trace maps verified.")
