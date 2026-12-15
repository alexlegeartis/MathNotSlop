
import sympy as s
t,x=s.symbols('t x')
q=s.sqrt(5)
a=(q-1)/4;b=-(q+1)/4
Q=s.Rational
c=s.expand
cs=(1,a,b,b,a)
def dir_(i,z):
    p=[s.S(0)]*5
    p[i%5]=1-z;p[(i+1)%5]=z;return s.Matrix(p)
p=[dir_(0,t),dir_(0,2*t),dir_(1,0),dir_(1,2*t),dir_(2,0),
   dir_(2,2*t),dir_(2,t+Q(1,2)),dir_(3,0),dir_(3,2*t),dir_(4,0),
   dir_(4,2*t),dir_(0,0)]
G0=s.Matrix([[cs[(i-j)%5] for j in range(5)] for i in range(5)])
def d2(i,j):
    v=p[i]-p[j];return c((v.T*G0*v)[0])
paths={(0,1):(11,10),(0,3):(1,5),(0,4):(1,3),(0,5):(11,0),(0,6):(1,6),
       (1,2):(10,8),(1,4):(10,9),(1,5):(10,0),(2,3):(8,7),(2,4):(8,9),
       (2,5):(8,0),(2,6):(8,6),(3,4):(5,3),(3,6):(7,6),(5,6):(0,6)}
L={key:d2(*v) for key,v in paths.items()}
L[4,5]=c(2*(1-a)*((1+(3*a-2)*t)**2+9*(1-a*a)*t*t))
L[0,2]=x
def det(D,i,j,k,m):
    l=lambda a,b:D[tuple(sorted((a,b)))] if a!=b else s.S(0)
    order=(j,k,m)
    G=s.Matrix([[(l(i,u)+l(i,v)-l(u,v))/2 for v in order]for u in order])
    return c(G.det())
def pol(ring):
    return [det(L,0,2,a,b) for a,b in zip(ring,ring[1:]+ring[:1])]
def upper(P):
    A,B,C=s.Poly(P,x).all_coeffs()
    return c(C-B*B/(4*A)),A,B,C
p3=det(L,1,2,4,5)
big=pol([1,4,3,6,5])
small=pol([4,3,6,5])


reduce=lambda z:s.expand(s.radsimp(s.cancel(z,extension=q)))
def endpoint(T,U,eps):
 RING=[4,3,6,5] if eps else [1,4,3,6,5]
 ex=[0,1,0,1] if eps else [0,0,0,0,0]
 x0=(5+q)/2+t*U if eps else U
 ell=lambda i,j:L[tuple(sorted([i,j]))]
 Z=[x0+ell(0,i)-ell(2,i) for i in RING]
 B=[reduce((4*x0*ell(0,i)-zz**2)/t**(2*ee)) for i,zz,ee in zip(RING,Z,ex)]
 Cb=[]
 for j in range(len(RING)):
    k=(j+1)%len(RING)
    cc=(t**(2*ex[j])*B[j]+t**(2*ex[k])*B[k]+(Z[j]-Z[k])**2-4*x0*ell(RING[j],RING[k]))/2
    Cb.append(reduce(cc/t**(ex[j]+ex[k])))
 def ev(list):return [reduce(z.subs(t,T)) for z in list]
 B,Cb,Z=map(ev,(B,Cb,Z))
 F=[reduce(B[j]*B[(j+1)%len(RING)]-Cb[j]**2) for j in range(len(RING))]
 if eps:
    for j in (0,2):
       k=j+1
       assert Cb[j]<0<Cb[k]
       assert reduce(Cb[j]**2*F[k]-Cb[k]**2*F[j])==0
       assert Cb[j]*Cb[k]<0
    # The two pair products have zero imaginary part and strictly negative real part.
    assert reduce(Z[1]-2*x0.subs(t,T))==0 and Z[3]==0
 else:
    den=[1,(1+q)/2,(3+q)/4,(5+3*q)/8,(1+q)/4]
    assert all(h>0 and reduce(h*h*F[0]-f)==0 for h,f in zip(den,F))
    A=1;G=0
    for c0,h in zip(Cb,den):
       A,G=reduce(A*c0-G*h*F[0]),reduce(A*h+G*c0)
    assert G==0 and A>0
    print('Exact five-ring phase closes at t=1/4.')
    # Horizontal basis scales are sqrt(B0), sqrt(F0/B0); unscale only at the end if needed.
    rad=[(1,0)]
    for i in range(len(RING)-1):
        X,Y=rad[i]
        rad.append((reduce((Cb[i]*X-den[i]*(F[0]/B[0])*Y)/B[i]),
                    reduce((den[i]*B[0]*X+Cb[i]*Y)/B[i])))
    assert rad[2][1]==0 and reduce(rad[3][1]-rad[4][1])==0
    v3=(rad[2][0],Z[2]);v65=(rad[3][0]-rad[4][0],Z[3]-Z[4]);v12=(rad[0][0],Z[0]-2*x0)
    assert reduce(v3[0]*v65[1]-v3[1]*v65[0])==0
    assert reduce(v12[0]*v65[1]-v12[1]*v65[0])==0
endpoint(0,4*q-20,True)
endpoint(Q(1,4),(5+q)/4,False)
print("Exact normalized four-ring and five-ring endpoint anchors verified.")
