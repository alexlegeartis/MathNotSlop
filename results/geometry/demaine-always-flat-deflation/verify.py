X=[0,25,9,116,100,125]
Y=[[0,45,9,9,45,0],[0,5,9,9,45,0],[0,5,9,9,5,0]]
diags=[(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)]
def det(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def cross(a,b,c,d): return det(a,b,c)*det(a,b,d)<0 and det(c,d,a)*det(c,d,b)<0
expected=[{(0,2),(3,5)},{(3,5)},{(1,4)}]
for y,ans in zip(Y,expected):
 P=list(zip(X,y))
 assert all(det(P[(i-1)%6],P[i],P[(i+1)%6])!=0 for i in range(6))
 for i,j in diags:
  a,b,c,d=P[i],P[(i+1)%6],P[j],P[(j+1)%6]
  assert det(a,b,c)*det(a,b,d)>0 or det(c,d,a)*det(c,d,b)>0
 passed=set()
 for i,j in diags:
  s=[det(P[i],P[j],P[k]) for k in range(i+1,j)]
  t=[det(P[i],P[j],P[k]) for k in list(range(j+1,6))+list(range(i))]
  assert all(v for v in s+t)
  if not (all(v*s[0]>0 for v in s) and all(v*t[0]>0 for v in t) and s[0]*t[0]<0):continue
  f=X[j]-X[i]
  Q=[(x,f*(2*y[i]-z)+2*(y[j]-y[i])*(x-X[i]) if i<k<j else f*z) for k,(x,z) in enumerate(P)]
  if not any(cross(Q[a],Q[(a+1)%6],Q[b],Q[(b+1)%6]) for a,b in diags):passed.add((i,j))
 assert passed==ans
for y,checks in [(Y[1],[(1,0,4,5)]),(Y[2],[(4,0,3,5)]),([0,5,1,1,5,0],[(2,0,1,5),(3,0,4,5)])]:
 P=list(zip(X,y))
 for k,a,b,c in checks:
  v=[det(P[a],P[b],P[k]),det(P[b],P[c],P[k]),det(P[c],P[a],P[k])]
  assert all(z*v[0]>0 for z in v)
print("All limiting certificate checks passed")
