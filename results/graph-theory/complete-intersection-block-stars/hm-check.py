from fractions import Fraction as Q
from math import comb
n=0
for r in range(2,46):
    for k in range(2,r+1):
        for mu in (2*r,2*r+1,2*r+10):
            C={j:comb(mu-k-1,r-j) for j in range(1,k+1)}
            for j in range(1,k):
                assert Q(C[j+1]*C[k+1-j],C[j]*C[k-j]) == Q(
                    (r-j)*(r-k+j),(mu-r-j)*(mu-r-k+j))
                assert (C[j]*C[1]>C[k]*C[k+1-j]) == (mu>2*r)
            n+=1
print(n, "Hilton--Milner coefficient cases")
