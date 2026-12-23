from fractions import Fraction as F

# a+b sqrt(2), both a,b rational.
def z(a,b=0): return F(a),F(b)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def sub(x,y): return add(x,neg(y))
def mul(x,y): return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def nonneg(x):
 a,b=x
 if a>=0 and b>=0:return True
 if a<=0 and b<=0:return a==b==0
 if a>0:return a*a>=2*b*b
 return 2*b*b>=a*a

def vec(x,y):return z(x),z(y)
def plus(x,y):return add(x[0],y[0]),add(x[1],y[1])
def minus(x,y):return sub(x[0],y[0]),sub(x[1],y[1])
def dot(x,y):return add(mul(x[0],y[0]),mul(x[1],y[1]))
def J(x):return neg(x[1]),x[0]
def nv(x):return neg(x[0]),neg(x[1])

C=[z(1),z(0,F(1,2)),z(0),z(0,-F(1,2)),z(-1),z(0,-F(1,2)),z(0),z(0,F(1,2))]
def R(x,j):
 c,s=C[j%8],C[(2-j)%8]
 return sub(mul(c,x[0]),mul(s,x[1])),add(mul(s,x[0]),mul(c,x[1]))
Q=z(-1,1);Q2=mul(Q,Q)
corners=[vec(0,0),vec(1,0),vec(1,1),vec(0,1)]
U=[vec(*p) for p in [(1,0),(0,0),(-1,1),(0,2),(1,3),(1,2),(0,1),(1,1),(2,2)]]
H=[vec(*p) for p in [(1,0),(0,1),(0,2),(1,3),(2,3),(1,2),(1,1),(2,2)]]
# (suffix start, rotation sign, separating-normal codes in lexicographic i,j order).
moves=[
 (3,1,"111111111111110000"),
 (7,-1,"11110000303000"),
 (7,-1,"10000000303000"),
 (7,-1,"10000033333333"),
 (5,1,"11101100000003333333"),
 (6,-1,"100000000000333233"),
 (5,1,"11001000000000003333"),
 (5,1,"11001000000000000000"),
 (4,1,"11111111111101110000"),
 (2,1,"21111112111111"),
 (1,1,"22222222"),
]
ang=[0]*9
O=[vec(0,0)]*9
counts=[]
BASE=[(vec(2,0),H[0])]+[(H[j-1],H[j]) for j in range(1,8)]+[(H[7],vec(3,3))]
def sign(x):
 if x==z(0): return 0
 return 1 if nonneg(x) else -1
def orient(a,b,c): return sign(dot(J(minus(b,a)),minus(c,a)))
def contains(a,b,c):
 return orient(a,b,c)==0 and sign(dot(minus(c,a),minus(c,b)))<=0
def meet(a,b,c,d):
 return (orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0
         or contains(a,b,c) or contains(a,b,d) or contains(c,d,a) or contains(c,d,b))
core_checks=0

def verify_core():
 global core_checks
 core_checks+=1
 B=[[plus(O[i],R(b,ang[i])) for b in BASE[i]] for i in range(9)]
 for i,(a,b) in enumerate(B):
  for j in range(i+1,9):
   c,d=B[j]
   if j==i+1:
    assert b==c and a!=b and c!=d
    assert orient(a,b,d)!=0 or sign(dot(minus(a,b),minus(d,c)))<0,(i,j)
   else:
    assert not meet(a,b,c,d),(i,j)
verify_core()

def bern(A,B,C):
 a=add(A,C)
 b=mul(B,Q)
 c=mul(sub(C,A),Q2)
 return a,add(a,b),add(a,add(add(b,b),c))

for k,ss,code in moves:
 h=plus(O[k],R(H[k-1],ang[k]))
 assert h==plus(O[k-1],R(H[k-1],ang[k-1]))
 P=[[minus(plus(O[i],R(plus(U[i],d),ang[i])),h) for d in corners] for i in range(9)]
 pairs=[(i,j) for i in range(k) for j in range(k,9)]
 assert len(pairs)==len(code)
 for (i,j),axis in zip(pairs,map(int,code)):
  assert 0<=axis<4
  n=R(vec(1,0),ang[i]+2*axis)
  for x in P[j]:
   for y in P[i]:
    A=dot(n,x)
    B=dot(n,J(x) if ss==1 else nv(J(x)))
    C0=neg(dot(n,y))
    assert all(nonneg(a) for a in bern(A,B,C0)),(k,ss,i,j,axis)
 counts.append(len(pairs))
 for j in range(k,9):
  O[j]=plus(h,R(minus(O[j],h),ss))
  ang[j]=(ang[j]+ss)%8
 for j in range(8):
  assert plus(O[j],R(H[j],ang[j]))==plus(O[j+1],R(H[j],ang[j+1]))
 verify_core()
W=[plus(O[0],R(BASE[0][0],ang[0]))]+[plus(O[j],R(H[j],ang[j])) for j in range(8)]+[plus(O[8],R(BASE[8][1],ang[8]))]
assert all(p[1]==z(0) for p in W)
assert all(nonneg(sub(x[0],y[0])) and x[0]!=y[0] for x,y in zip(W,W[1:]))
assert W[-1]==(z(-2,-5),z(0))
assert core_checks==1+len(moves)
print(f"Verified {sum(counts)} moving/fixed pairs, {48*sum(counts)} Bernstein signs, "
      f"and {core_checks} simple-core stages. The final core is straight.")
