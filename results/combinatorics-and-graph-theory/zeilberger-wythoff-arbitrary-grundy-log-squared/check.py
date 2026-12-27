"""Independent correctness replay of exact linked-list tile algorithm.
No external packages. Small forced B just for tractable exhaustive key table.
This is not a timing benchmark; asymptotic complexity uses B~log2(N)/8.
"""
def naive(a,b):
 A=[[0]*(b+1) for _ in range(a+1)]
 for i in range(a+1):
  for j in range(b+1):
   s={A[u][j] for u in range(i)}|{A[i][v] for v in range(j)}|{A[i-d][j-d] for d in range(1,min(i,j)+1)}
   g=0
   while g in s:g+=1
   A[i][j]=g
 return A

def make_table(B):
 K=1<<(4*B)
 D=B*B
 initial_head=[-1]*K; initial_next=[-1]*(K*D);initial_prev=[-1]*(K*D)
 for key in range(K):
  prev=-1
  for i in range(B):
   for j in range(B):
    if (key>>i|key>>(B+j)|key>>(2*B+B+j-i))&1: continue
    idx=i*B+j;pos=key*D+idx
    if prev<0: initial_head[key]=idx
    else: initial_next[key*D+prev]=idx
    initial_prev[pos]=prev
    prev=idx
 return initial_head,initial_next,initial_prev

def solve(a,b,B,table):
 H=((a+B)//B)*B; J=((b+B)//B)*B
 L=H+J+min(H,J)+1
 R=[[0]*L for _ in range(H//B)]; C=[[0]*L for _ in range(J//B)];D=[[0]*L for _ in range((H+J)//B+2)]
 vals=[[None]*J for _ in range(H)]
 K=1<<(4*B); size=B*B;quota=3*B+1; offset=H
 nh,nn,np=table
 for i0 in range(0,H,B):
  for j0 in range(0,J,B):
   k0=(j0-i0+offset)//B-1
   r,c,d0,d1=R[i0//B],C[j0//B],D[k0],D[k0+1]
   head=nh.copy(); nxt=nn.copy();prv=np.copy()
   counts=[[] for _ in range(size)];alive=size
   for g in range(L):
    key=r[g]|(c[g]<<B)|(d0[g]<<(2*B))|(d1[g]<<(3*B))
    idx=head[key]
    while idx!=-1:
     successor=nxt[key*size+idx]
     counts[idx].append(g)
     if len(counts[idx])==quota:
      alive-=1
      for k in range(K):
       i,j=divmod(idx,B)
       if (k>>i|k>>(B+j)|k>>(3*B+j-i))&1:continue
       pos=k*size+idx;p=prv[pos];q=nxt[pos]
       if p<0:head[k]=q
       else:nxt[k*size+p]=q
       if q>=0:prv[k*size+q]=p
     idx=successor
    if not alive:break
   for i in range(B):
    for j in range(B):
     d=B+j-i
     for g in counts[i*B+j]:
      forbidden=(r[g]>>i|c[g]>>j|((d0[g]|d1[g]<<B)>>d))&1
      if not forbidden:
       vals[i0+i][j0+j]=g;r[g]|=1<<i;c[g]|=1<<j
       (d0 if d<B else d1)[g]|=1<<(d%B)
       break
     else:raise AssertionError((i0,j0,i,j))
 return [line[:b+1] for line in vals[:a+1]]
if __name__=="__main__":
 s=0
 for B,rectangles in [(1,[(0,0),(0,9),(3,7),(30,40),(60,66)]),(2,[(0,0),(1,9),(7,4),(20,21),(40,49)]),(3,[(1,0),(7,8),(10,9),(15,12),(24,25)])]:
  table=make_table(B)
  for a,b in rectangles:
   got=solve(a,b,B,table);want=naive(a,b)
   assert got==want,(B,a,b)
   s+=(a+1)*(b+1)
 print('optimized linked-list table exact comparisons:',s)

