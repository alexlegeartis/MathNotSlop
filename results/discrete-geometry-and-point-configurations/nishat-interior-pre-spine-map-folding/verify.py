from itertools import permutations
def valid(w, left_odd, b, left=False, right=False):
    k=len(w)//2
    p={q:j for j,q in enumerate(w)}
    E=[[],[],[]]
    def add(c,u,v,lt):
        a,d=p[u],p[v]
        if (a<d)!=lt:return False
        E[c].append(tuple(sorted((a,d))))
        return True
    for i in range(k):
        if not add(2,2*i,2*i+1,bool(b)^((left and i==0) or (right and i==k-1))):return False
    for i in range(k-1):
        a=left_odd^(i%2==1)
        end=(left and i==0) or (right and i==k-2)
        if not add(i%2,2*i,2*i+2,a):return False
        if not add(i%2,2*i+1,2*i+3,a if end else not a):return False
    return not any(a<c<d<e for group in E for a,d in group for c,e in group)
def step(S,p,b,left=False,right=False):
    out=set()
    for w in S:
        for i in range(7):
            for j in range(8):
                q=list(w);q.insert(i,6);q.insert(j,7)
                if valid(q,p,b,left,right):
                    out.add(tuple(x-2 for x in q if x>=2))
    return out
def W(*words):
    return {tuple(map(int,w)) for w in words}

A = [W("013542"), W("104235","410235")]
B = [W("153240"), W("201453","240153","245013")]
C = [W("351042"), W("042351")]
D = [W("153240"), W("240153")]
for b in (0,1):
    assert {w for w in permutations(range(6)) if valid(w,True,b,left=True)} == A[b]
    assert step(A[b],True,b,left=True) == B[b]
    assert step(B[b],False,b) == C[b]
    assert step(C[b],True,b) == D[b]
    assert step(D[b],False,b) == C[b]
    assert step(C[b],True,b,right=True) == set()
    assert step(D[b],False,b,right=True) == set()
print("Both orientations: odd/even cycle verified; both final transitions empty.")
