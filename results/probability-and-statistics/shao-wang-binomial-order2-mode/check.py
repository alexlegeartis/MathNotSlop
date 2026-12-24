a,b=[1],[2]
total=0
for n in range(1001):
 p=a
 assert sum(p)==2**n
 for r,v in enumerate(p):
  d=(p[r+1] if r+1<len(p) else 0)-v
  assert (d>0)==(n>=6*r+5) and d!=0
  total+=1
 c=b+[0]
 for i,v in enumerate(a):
  c[i]+=v;c[i+1]+=v
 while c and not c[-1]:c.pop()
 a,b=b,c
print(total,'exact adjacent differences checked')
