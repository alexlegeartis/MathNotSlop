from itertools import combinations

def canon(g):
    def rooted(x,p):
        return '('+''.join(sorted(rooted(y,x) for y in g[x] if y!=p))+')'
    return min(rooted(x,None) for x in range(len(g)))

def parse(s):
    g=[]; stack=[]
    for c in s:
        if c=='(':
            x=len(g); g.append(set())
            if stack:
                g[x].add(stack[-1]); g[stack[-1]].add(x)
            stack.append(x)
        else:
            stack.pop()
    return g

def pred(s):
    g=parse(s); out=set()
    for x in range(len(g)):
        if len(g[x])<3:
            continue
        for a in g[x]:
            y,p=a,x
            while len(g[y])==2:
                y,p=next(z for z in g[y] if z!=p),y
            if len(g[y])!=1:
                continue
            B=sorted(g[x]-{a})
            for j in range(1,len(B)):
                for C in combinations(B,j):
                    h=[set(z) for z in g]
                    for z in C:
                        h[x].remove(z); h[z].remove(x)
                        h[y].add(z); h[z].add(y)
                    out.add(canon(h))
    return out

T=[set() for _ in range(12)]
for a,b in [(0,1),(0,2),(0,3),(0,4),(0,5),(1,6),
            (1,7),(1,8),(2,9),(2,10),(2,11)]:
    T[a].add(b); T[b].add(a)
top=canon(T); layers=[{top}]
for i in range(7):
    layers.append(set().union(*(pred(s) for s in layers[-1])))
layers.reverse()
assert [len(L) for L in layers]==[1,6,20,33,33,18,6,1]
assert [sum(len(pred(s)) for s in L) for L in layers]==[0,6,41,114,144,100,34,6]
below={}; mu={}
for level in layers:
    for s in sorted(level):
        A=pred(s)
        below[s]=A.union(*(below[t] for t in A))
        mu[s]=1 if not A else -sum(mu[t] for t in below[s])
assert [sum(mu[s] for s in L) for L in layers]==[1,-6,21,-48,68,-50,12,2]
assert mu[top]==2
print(mu[top])

