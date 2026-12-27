from fractions import Fraction as Q
from itertools import combinations
lines=[(-10,-15),(3,-10),(6,-28),(7,12),(10,-12),(17,-2)]
ps=list(combinations(range(6),2))
P=[]
for i,j in ps:
    a,b=lines[i];c,d=lines[j];x=Q(d-b,a-c);P.append((x,a*x+b))
A=(Q(1000),Q(5972));B=(Q(1000),Q(9988));C=(Q(-1000),Q(-6988))
def ori(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
assert ori(A,B,C)>0
assert all(min(ori(A,B,p),ori(B,C,p),ori(C,A,p))>0 for p in P)
def intersect_line_edge(i,a,b):
    k,c=lines[i];d1=a[1]-k*a[0]-c;d2=b[1]-k*b[0]-c
    assert d1*d2<0
    t=d1/(d1-d2);return tuple((1-t)*x+t*y for x,y in zip(a,b))
Q6=intersect_line_edge(0,B,C);Q11=intersect_line_edge(5,C,A)
P += [A,B,Q6,C,Q11]
assert P[17]==(Q(-189375,2311),Q(1859085,2311))
assert P[19]==(Q(-12650,263),Q(-215576,263))
paths=[[2,4,0,3,1],[6,8,0,7,5],[9,10,11,1,5],
       [9,6,2,13,12],[10,14,3,7,12],[11,14,8,4,13]]
for i,path in enumerate(paths):
    assert set(path)=={j for j,p in enumerate(ps) if i in p}
    assert [P[j][0] for j in path]==sorted(P[j][0] for j in path)
delE={(2,4),(0,8),(3,7),(11,14)}
E=set(tuple(sorted(e)) for path in paths for e in zip(path,path[1:]))-delE
E|={(5,15),(12,16),(2,17),(9,18),(11,19)}
E|={tuple(sorted((15+i,15+(i+1)%5))) for i in range(5)}
assert len(E)==30 and len(set(P))==20
# G(10,2) explicit isomorphism
mapping=[0,3,1,11,19,18,17,2,13,4,7,14,5,10,15,9,16,6,12,8]
assert sorted(mapping)==list(range(20))
H=set()
for i in range(10):
    for a,b in ((i,(i+1)%10),(i,10+i),(10+i,10+(i+2)%10)):
        H.add(tuple(sorted((mapping[a],mapping[b]))))
assert H==E
# No proper edge crossing or vertex in an edge's interior.
def cross(a,b,c,d):
    return (ori(P[a],P[b],P[c])*ori(P[a],P[b],P[d])<0
            and ori(P[c],P[d],P[a])*ori(P[c],P[d],P[b])<0)
for a,b in E:
    for c,d in E:
        assert not cross(a,b,c,d)
    for i in set(range(20))-{a,b}:
        if ori(P[a],P[b],P[i])==0:
            s=sum((P[i][j]-P[a][j])*(P[i][j]-P[b][j]) for j in (0,1))
            assert s>0
# Distinct supporting lines, nine suffice.
ls=[(Q(k),Q(-1),Q(c)) for k,c in lines]
for a,b in ((A,B),(B,C),(C,A)):
    x1,y1=a;x2,y2=b
    ls.append((y2-y1,x1-x2,x2*y1-x1*y2))
assert all(any(all(a*P[i][0]+b*P[i][1]+c==0 for i in e)
               for a,b,c in ls) for e in E)
print('PASS: 20 distinct vertices, 30 edges, dodecahedron, crossing-free, 9 lines')
