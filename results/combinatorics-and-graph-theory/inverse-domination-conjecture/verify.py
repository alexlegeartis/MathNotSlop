from itertools import combinations
n=8
N=[225,134,38,88,184,53,73,147]
C=[sum(1<<i for i in p) for p in ([0,4],[1,2,3,6],[5,7])]
assert sum(C)==255 and (C[0]&C[1])==(C[0]&C[2])==(C[1]&C[2])==0
assert all(N[i]>>i&1 for i in range(n))
assert all(((N[i]>>j)&1)==((N[j]>>i)&1) for i in range(n) for j in range(n))
def covered(U):
 ans=0
 for i in range(n):
  if U>>i&1:ans|=N[i]
 return ans
def independent(U):
 return all(not(N[i] & U & ~(1<<i)) for i in range(n) if U>>i&1)
def rainbow(U):return all(U&c for c in C)
gamma=min(U.bit_count() for U in range(256) if covered(U)==255)
alpha=max(U.bit_count() for U in range(256) if independent(U))
tau=min(U.bit_count() for U in range(256) if covered(U)==255 and rainbow(U))
mins=[U for U in range(256) if covered(U)==255 and U.bit_count()==gamma]
assert gamma==3 and alpha==3 and tau>=4
assert all(sum((covered(U)&c)==c for c in C)<=U.bit_count() for U in range(256))
print('edges',[(i,j) for i in range(n) for j in range(i+1,n) if N[i]>>j&1])
print('alpha,gamma,rainbow_gamma',alpha,gamma,tau)
print('minimum dominating sets',mins)
print('rainbow witness',next(U for U in range(256) if covered(U)==255 and rainbow(U) and U.bit_count()==tau))
print('Hall verified for all 256 subsets')
# Visible graph: 0..23 copies, 24..32 C, 33..41 D.
edges=set()
def e(i,j):edges.add(tuple(sorted((i,j))))
for h in range(3):
 for i in range(8):
  for j in range(i+1,8):
   if N[i]>>j&1:e(8*h+i,8*h+j)
 for k,c in enumerate(C):
  for i in range(8):
   if c>>i&1:e(8*h+i,33+3*h+k)
for i in range(9):e(24+i,33+i)
for i,j in combinations(range(9),2):
 e(24+i,24+j);e(33+i,33+j)
NG=[1<<i for i in range(42)]
for i,j in edges:NG[i]|=1<<j;NG[j]|=1<<i
def cov(U):
 v=0
 for i in U:v|=NG[i]
 return v
D=set(range(33,42));assert cov(D)==(1<<42)-1
# Each H copy uses min dominating triple {0,1,3} (mask 11; colors A,B)
# plus C vertex of omitted C color.
T={8*h+i for h in range(3) for i in (0,1,3)}|{24+3*h+2 for h in range(3)}
assert len(T)==12 and not T&D and cov(T)==(1<<42)-1
# Each H copy uses independent mask 42 = {1,3,5}, omitting A.
# Add D of copy0 color A; C different label, no conflict.
I={8*h+i for h in range(3) for i in (1,3,5)}|{33,25}
assert len(I)==11 and all(tuple(sorted((i,j))) not in edges for i,j in combinations(I,2))
print('G',len(NG),'vertices',len(edges),'edges; explicit inverse domination upper12 and independence lower11 PASS')
print('D',sorted(D),'T',sorted(T),'I',sorted(I))
