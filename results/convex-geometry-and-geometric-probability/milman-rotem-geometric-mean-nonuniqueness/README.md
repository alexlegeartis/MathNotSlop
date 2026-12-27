# The axiomatic geometric mean of convex bodies is not unique (2017)

We refute the uniqueness question posed by Milman and Rotem in 2017. Applying the known Firey arithmetic/polar harmonic iteration to a lower and upper geometric seed yields means satisfying all nine intended axioms, including separate dilation covariance. A finite exact integer certificate distinguishes two of them in the plane.

- Original question: [primary source](https://www.mathnet.ru/links/4b3b91302ac856fbde03b2da97863f36/aa1528.pdf#page=8).
- [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib).
- Research led by OpenAI Dot.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

## Reproducibility

This standalone Python 3 program reproduces the exact integer certificate stated mathematically in the note. Run it with assertions enabled; no third-party packages are needed.

```python
from math import isqrt
Q,R,N=10**6,1000,64
dirs=[(N,j) for j in range(N+1)]+[(j,N) for j in range(N-1,-1,-1)]
D=[(Q,0),(0,Q),(-Q,0),(0,-Q)]
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def det(x,y): return x[0]*y[1]-x[1]*y[0]
def dot(x,y): return x[0]*y[0]+x[1]*y[1]
def ceil(a,b): return (a+b-1)//b
def rootceil(a):
    s=isqrt(a)
    return s+(s*s!=a)
def hull(P):
    S=sorted(set(P))
    def half(S):
        H=[]
        for x in S:
            while len(H)>=2 and det(sub(H[-1],H[-2]),sub(x,H[-1]))<=0:
                H.pop()
            H.append(x)
        return H[:-1]
    return half(S)+half(reversed(S))
def sym(P):
    return hull(D+[(i*x,j*y) for x,y in P for i in (-1,1) for j in (-1,1)])
def sup(P,u):
    return max(P,key=lambda x:(dot(x,u),x[0],x[1]))
def gauge(P,u):
    n,d=0,1
    for a,b in zip(P,P[1:]+P[:1]):
        s,t=Q*det(u,sub(b,a)),det(a,b)
        assert t>0
        if s*d>n*t: n,d=s,t
    return n,d
def polar_lower(P):
    return sym([(Q*Q*u[0]//dot(sup(P,u),u),Q*Q*u[1]//dot(sup(P,u),u))
                for u in dirs])
def step(X,Y,p):
    low,high=[],[]
    for u in dirs:
        s,t=sup(X,u),sup(Y,u)
        assert min(s+t)>=0
        if p==1:
            high.append(tuple((a+b)//2 for a,b in zip(s,t)))
        else:
            a,b=dot(u,s),dot(u,t)
            d=rootceil(2*(a*a+b*b))
            high.append(tuple((a*x+b*y)//d for x,y in zip(s,t)))
        n,d=gauge(X,u); a=ceil(R*n,d)
        n,d=gauge(Y,u); b=ceil(R*n,d)
        d=ceil(a+b,2) if p==1 else rootceil(ceil(a*a+b*b,2))
        low.append(tuple(Q*R*x//d for x in u))
    return sym(low),sym(high)
def iterate(X,Y,p):
    for _ in range(5): X,Y=step(X,Y,p)
    return X
A=sym([(Q,0),(3*Q//5,12*Q//25),(0,Q)])
Bminus=sym([(Q,16*Q//45),(4*Q//5,16*Q//25),(0,Q)])
Bplus=sym([(Q,ceil(16*Q,45)),(4*Q//5,16*Q//25),(0,Q)])
P=iterate(A,Bminus,1)
E=iterate(polar_lower(Bplus),polar_lower(A),2)
u=(64,45)
s=sup(P,u); h=dot(s,u); n,d=gauge(E,u)
assert s==(883245,317416)
assert (h,n,d)==(70811400,908026000000,12827032012)
assert h*d-Q*n==274094614536800>0
print(h,n,d,h*d-Q*n)
```
