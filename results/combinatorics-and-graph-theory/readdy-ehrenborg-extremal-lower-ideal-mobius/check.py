from math import comb
for r in range(2,31):
 q=r-1
 for n in range(1,101):
    b=[1]
    for i in range(n): b.append(comb(n,i)*r**(n-i)*q**i-b[-1])
    k=(n*q+r+q-1)//(r+q)
    assert b[k]==max(b[1:])
    assert [j for j in range(1,n+1) if b[j]==b[k]]==[k]
    assert b[k]>=b[0]
print('2900 (r,n) pairs and exact unique cutoffs verified.')
