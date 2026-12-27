import sympy as S
Q=S.Rational
s=list(map(Q,["-.999","-1.001",".999","1.001"]))
c=[Q(1,4),Q(14,5),Q(1,4),Q(14,5)]
A=S.diag(*[s[(i-1)%4] for i in range(4)])
G=S.eye(4)
for i in range(4):
    j=(i+1)%4
    A[i,j]=c[i]
    G[i,j]=G[j,i]=(s[j]-s[i])/c[i]
G[0,2]=G[2,0]=Q(101,500)
G[1,3]=G[3,1]=-Q(5,28)
assert all(sum(abs(G[i,j]) for j in range(4)
               if j!=i)<1 for i in range(4))
q=A.charpoly()
assert [S.sign(q.eval(t)) for t in [-2,-1,0,1,2]] == [1,-1,1,-1,1]
P=S.eye(3)
for i in range(4):
    j=(i+1)%4
    ei=S.eye(4)[:,i]
    ej=S.eye(4)[:,j]
    B=A-s[i]*S.eye(4)
    assert B*ej==c[i]*ei
    assert (ei.T*G*A*ei)[0]==s[i]
    di=ei.T*(B.T*G+G*B)
    D=c[i]*B.inv()*(S.eye(4)+ej*di/c[i])
    D=D.extract([k for k in range(4) if k!=j],
                [k for k in range(4) if k!=i])
    P=D*P
p=P.charpoly()
assert p.all_coeffs()==[1,
    -Q(13366635060673287333637769321,
       17951812744140625000000000000),
    -Q(33384747157369967963102208751,
       140742211914062500000000000000),
    -Q(6261082129,375156250000)]
assert p.eval(Q(499,500))<0<p.eval(Q(999,1000))
_,a,b,d=p.all_coeffs()
assert -Q(745,1000)<a<-Q(744,1000)
assert -Q(17,1000)<d<-Q(16,1000)
print('PASS')
