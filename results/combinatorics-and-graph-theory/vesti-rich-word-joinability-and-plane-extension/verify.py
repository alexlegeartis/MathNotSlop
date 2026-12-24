from itertools import product

def fac(w):
    return {w[i:j] for i in range(len(w)+1) for j in range(i,len(w)+1)}

def pal(w):
    return w == w[::-1]

def rich(w):
    return sum(map(pal, fac(w))) == len(w)+1

def signature(w):
    p = max((w[:i] for i in range(len(w)+1) if pal(w[:i])), key=len)
    s = max((w[i:] for i in range(len(w)+1) if pal(w[i:])), key=len)
    return p,s

W = sorted([''.join(s) for n in range(1,10) for s in product('01',repeat=n)
            if rich(''.join(s))], key=lambda w:(len(w),w))
F = {w:{signature(t):t for t in fac(w)} for w in W}
T, U = [0]*11, []
for i,u in enumerate(W):
    for v in W[i:]:
        n = len(u)+len(v)
        if n > 10: break
        if any(k in F[v] and F[v][k]!=t for k,t in F[u].items()): continue
        T[n] += 1
        if u not in v and v not in u and not rich(u+v) and not rich(v+u):
            U.append((u,v))
assert T[2:] == [3,8,26,64,164,384,904,2040,4558]
assert set(U) == {('0011','110100'), ('1100','001011')}

from collections import Counter
M = (1,2,4,8,16,32,64,124,109,38,109,124,64,32,16,8,4,2)
assert M[:7] == tuple(1 << i for i in range(7))

def word(x):
    return ''.join(str((x & m).bit_count() % 2) for m in M)

def count_palindromes(s):
    return len({s[i:j] for i in range(len(s)+1)
                      for j in range(i,len(s)+1)
                      if s[i:j] == s[i:j][::-1]})

assert Counter(count_palindromes(word(x)*3) for x in range(128)) == {55:128}
print('All finite certificates passed.')

hist=Counter(); checks=0
for x in range(128):
    w=word(x)
    t=min(t for t in range(1,19) if 18%t==0 and w[:t]*(18//t)==w)
    hist[t]+=1
    for L in range(1,t):
        words={''.join(w[(i+j)%18] for j in range(L)) for i in range(t)}
        for P in words:
            if P!=P[::-1]: continue
            starts=[i for i in range(2*t+1) if ''.join(w[(i+j)%18] for j in range(L))==P]
            for a,b in zip(starts,starts[1:]):
                R=''.join(w[j%18] for j in range(a,b+L))
                assert R==R[::-1],(x,P,R)
                checks+=1
assert checks==12852
assert hist=={1:2,9:14,18:112}
print("Independent periodic return checks:",checks)
