"""Independent Bernstein check of the four unit-square Y nets.  Python 3 + SymPy.

Uses symbolic arithmetic only to expand polynomials and to verify Cayley–Menger
identities. All sign bounds use explicitly computed rational coefficients:
if z > 0 then t=(lo+hi*z)/(1+z) runs over (lo,hi), so nonnegative coefficients
of (1+z)^n f(t), at least one positive, certify f(t)>0 there.
"""
from math import comb
from itertools import combinations
import sympy as s

t=s.Symbol('t')
Q=s.Rational
g=t*t+3*t-2
L,R=Q(14,25),Q(9,16)
assert g.subs(t,L)<0<g.subs(t,R)
def xy(arclength,side):
    p=arclength
    return [(p,0),(1,p-1),(3-p,1),(0,4-p)][side]
def edges(name):
    if name=='opp':
        bdy={'M':(Q(1,2),0),'N':((3+t)/2,1),'P':(3+t/2,3),
             'C':(2,1),'c':(1+t,1),'D':(3,2),'d':(3+t,3)}
        chords="MN Mc Md NP NC Nd PC PD".split()
        replaced='MP'
        # Develop P across the top QD / left AD' seam.
        u,v=xy(*bdy['P'])
        developed=(v-1,1-t-u)
        base='MNP'; apices='CD'
    else:
        bdy={'M':(Q(1,2),0),'N':(1+t/2,1),'P':((5+t)/2,2),
             'C':(2,1),'c':(3+t,3),'D':(3,2),'d':(2+t,2)}
        chords="MN MP Mc NC Nd Pc PD".split()
        replaced=None
        if name=='one':
            chords+=['NP','Cd']; base='NPC'; apices='MD'
        elif name=='two':
            chords+=['Md','Cd']; base='MCD'; apices='NP'
        elif name=='three':
            chords+=['Md']; base='MNP'; apices='CD'
            replaced='NP'
            # Develop P to the exterior of the top edge across C-D' / C'-D.
            u,v=xy(*bdy['P'])
            developed=(2-t-v,1+u)
        else:
            raise ValueError(name)
    dist={}
    for edge in chords+([replaced] if replaced else []):
        a,b=edge
        u,v=xy(*bdy[a])
        q,r=developed if edge==replaced else xy(*bdy[b])
        label=''.join(sorted((a.upper(), b.upper())))
        assert label not in dist
        dist[label]=s.expand((u-q)**2+(v-r)**2)
    assert set(dist)=={''.join(pair) for pair in combinations('CDMNP',2)}-{''.join(sorted(apices))}
    return dist,base,apices

checked=[]
def pos(f,lo,hi,ends=(False,False)):
    lo,hi=Q(lo),Q(hi)
    p=s.Poly(s.cancel(f),t,domain='QQ')
    assert p and lo<hi
    d=p.degree()
    a=[p.nth(i) for i in range(d+1)]
    # If t=(lo+hi*z)/(1+z), compute (1+z)^d f(t).
    b=[Q(0)]*(d+1)
    for i,v in enumerate(a):
        for j in range(i+1):
            for k in range(d-i+1):
                b[j+k]+=v*comb(i,j)*lo**(i-j)*hi**j*comb(d-i,k)
    assert b[0]>=0 and b[-1]>=0 and all(not flg or val>0 for flg,val in zip(ends,(b[0],b[-1]))),(f,lo,hi)
    assert min(b)>=0 and max(b)>0, (f,lo,hi)
    checked.append((p.degree(),lo,hi))

def measures(name):
    dist, base, apices=edges(name)
    def sq(a,b):return 0 if a==b else dist[''.join(sorted((a,b)))]
    a,b,c=base
    B,C=sq(a,b),sq(a,c)
    X=(B+C-sq(b,c))/2
    d=s.expand(B*C-X*X)
    P=[]; E=[]
    for v in apices:
        e=sq(a,v)
        U,V=(B+e-sq(b,v))/2,(C+e-sq(c,v))/2
        p,q=C*U-X*V,B*V-X*U # det(G) times projection coordinates
        P.append(list(map(s.expand,[d-p-q,p,q])))
        Ei=s.expand(e*d-U*p-V*q)
        # Independent Cayley-Menger consistency check.
        T=(a,b,c,v)
        CM=s.Matrix([[0,1,1,1,1]]+[[1]+[sq(i,j) for j in T] for i in T])
        assert s.expand(CM.det(method='berkowitz')-8*Ei)==0
        E.append(Ei)
    Comp=[s.expand(u*u*E[1]-v*v*E[0]) for u,v in zip(*P)]
    gap=Q(9,100)-sum(E)
    return d, P, E, Comp, gap, s.expand(gap*gap-4*E[0]*E[1])

for case,lo,hi in [('one',0,R),('two',L,Q(3,4)),('three',Q(3,4),1),('opp',0,Q(1,2))]:
    d,(u,v),E,c,b,delta=measures(case)
    before=len(checked)
    for f in [d,*E]:
        pos(f,lo,hi)
    for f in [b,delta]:
        pos(f,lo,hi,(True,True))
    if case=='one':
        # Coordinate 0: both positive.
        for f in [u[0],v[0]]:pos(f,lo,hi)
        # Coordinate 1: v positive; u nonnegative initially, otherwise v dominates.
        pos(v[1],lo,hi)
        pos(u[1],lo,Q(2,5))
        pos(-c[1],Q(2,5),hi,(True,True))
        # Coordinate 2: early v dominates; middle both positive; late u dominates.
        pos(v[2],lo,Q(9,20),(False,True))
        pos(-c[2],lo,Q(1,3),(False,True))
        pos(u[2],Q(1,3),hi,(True,True))
        pos(s.cancel(-c[2]/g),Q(9,20),hi,(True,True))
    elif case=='two':
        for f in [u[0],v[1],u[2],v[2],c[0],s.cancel(-c[1]/g)]:pos(f,lo,hi)
    elif case=='three':
        for f in [u[0],c[0],u[1],v[1],u[2],v[2]]:pos(f,lo,hi)
    else:
        for f in [u[0],v[0],u[1],c[1],v[2],-c[2]]:pos(f,lo,hi)
    print(case, len(checked)-before, 'polynomial signs: PASS')

# The two positive heights needed for the coplanar same2 switch.
d,P,E,c,b,delta=measures('two')
assert all(u.subs(t,Q(3,4))>0 for u in [d,*E])

# If A=M=(0,0), B=N=(1,0), C=P=(0,1) are affine coordinates,
# check explicit flat opposite endpoint and convex hull M,C,N,P,D.
d,P,E,c,b,delta=measures('opp')
hal=Q(1,2)
assert d.subs(t,hal)==Q(9,16) and [u.subs(t,hal) for u in E]==[0,0]
pc,pd=[tuple(s.cancel(u/d).subs(t,hal) for u in p) for p in P]
assert pc==(Q(1,3),Q(5,6),Q(-1,6)) and pd==(Q(1,3),Q(-1,6),Q(5,6))
pentagon=[(0,0),pc[1:],(1,0),(0,1),pd[1:]]
for i in range(5):
    (x,y),(u,v),(r,w)=[pentagon[(i+j)%5] for j in range(3)]
    assert (u-x)*(w-v)-(v-y)*(r-u)>0
assert Q(1,216)**2 < 3*Q(53,1000)**4
assert len(checked)==47
print("47 signs, nonzero-height switch, explicit flat endpoint, tetrahedral threshold: PASS")
