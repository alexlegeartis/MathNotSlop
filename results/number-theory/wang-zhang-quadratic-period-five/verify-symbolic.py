"""Symbolic check of the rational model, exceptional parameters, and known pairs."""
import sympy as s
u,y,z,t,w,c=s.symbols('u y z t w c')
Fp=u**6+8*u**5+22*u**4+22*u**3+5*u**2+6*u+1
A=-9-24*u-95*u**2-104*u**3-46*u**4-10*u**5-u**6
B=-9+3*u+6*u**2+u**3
Cp=(A+B*y)/(8*u**2*(u+3)**2)
Tp=-(3*u**3+16*u**2+19*u-3*y-3)/(4*u*(u+3))
T5=t**6+t**5+(11*c+3)*t**4+(18*c+11)*t**3+(19*c*c+19*c+44)*t*t+(17*c*c-24*c+36)*t+9*c**3+40*c*c+28*c+32
assert s.rem(s.cancel(T5.subs({t:Tp,c:Cp})).as_numer_denom()[0],y*y-Fp,y)==0
assert s.Poly(B,u).is_irreducible
assert s.gcd(s.Poly(Fp,u,modulus=367),s.Poly(s.diff(Fp,u),u,modulus=367)).degree()==0
for X,Y,R,c0,T0 in [
 (-2+w/3,s.Rational(17,3)-10*w/9,w*w-33,s.Rational(-2),(1-w)/2),
 (-s.Rational(1,2)+w/6,-s.Rational(22,3)-5*w/9,w*w+87,-s.Rational(4,3),-1)]:
    def val(f):
        a,b=s.together(f.subs({u:X,y:Y})).as_numer_denom()
        return s.rem(s.rem(a,R,w)*s.invert(s.rem(b,R,w),R,w),R,w)
    assert val(y*y-Fp)==val(Cp-c0)==val(Tp-T0)==0
for c0,ds in [
 (-2,[5,10,15]),(-s.Rational(4,3),[10,20]),(-s.Rational(16,9),[5,25]),(-s.Rational(64,9),[5,25])]:
    f=s.Poly(z*z+c0,z)
    v=s.Poly(z,z)
    for _ in range(5):v=v*v+c0
    Phi=(v-s.Poly(z,z)).exquo(f-s.Poly(z,z))
    assert sorted(g.degree() for g,e in s.factor_list(Phi)[1] for _ in range(e))==ds
print("Hyperelliptic model, two known pair values, and four factorization exclusions passed.")
