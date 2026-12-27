from math import isqrt, ceil
from collections import Counter

def floor_phi_inv(r):
    assert r>=0
    return (isqrt(5*r*r)-r)//2

def I0(r):
    return floor_phi_inv(r)+(r>0)

def constants(g):
    D=16*g; C=2*D+10; E=C+D; K=E+2; J=K
    T0=2*(J+2*g+2); m0=8*(2*J+4)
    return D,C,E,K,J,T0,m0

def initial(g):
    return tuple((0,(),()) for _ in range(g+1))

# State (normalized first empty diagonal, occupied diagonals beyond it,
# occupied columns normalized as coordinate minus current row minus I0).
# None is the distinguished symbol indicating no forward placement.
def step(state, ins, K):
    s=[]; occupied=set(); out=[]
    for h,(f,D,C) in enumerate(state):
        D=set(D); C=set(C)
        if ins>>h & 1:
            d=f
            while d in D or d in C or d in occupied:
                d+=1
            assert -K<=d<=K
            out.append(d); occupied.add(d)
            D.add(d); C.add(d)
            while f in D:
                f+=1
        else:
            out.append(None)
        C={z-1 for z in C if z-1>=f}
        D={z for z in D if z>f}
        s.append((f,D,C))
    z=ins&1
    state=tuple((f-z,tuple(sorted(v-z for v in D)),tuple(sorted(v-z for v in C))) for f,D,C in s)
    assert all(-K<=f<=K and all(-K<=x<=K for x in D+C) for f,D,C in state)
    return state,tuple(out)

def direct(n,g):
    _,_,_,K,_,_,_=constants(g)
    state=initial(g)
    reflected=[0]*n
    out=[]
    for r in range(n):
        state,w=step(state,((1<<(g+1))-1)^reflected[r],K)
        assert w[0] in (None,0)
        base=I0(r)
        for h,d in enumerate(w):
            if d is not None:
                b=r+base+d
                assert b>=r
                if r<b<n:
                    assert not reflected[b]>>h&1
                    reflected[b]|=1<<h
        out.append(w)
    return state, out

# compressed generator; k can be chosen arbitrarily >= m0.
# Python dictionaries are convenient for diagnostic; proof uses deterministic
# comparison trees for constant-size keys and a symbol trie for long words.
def compressed(n,g,k):
    _,_,_,K,J,T0,m0=constants(g)
    assert k>=m0
    n=((n+k-1)//k)*k
    length=I0(k)+2*J+3
    assert length<k
    base=min(n,4*k)
    state,prefix=direct(base,g)
    # Diagnostic interning by tuples; production use fixed-alphabet trie.
    words=[]; ids={}
    def intern(w):
        w=tuple(w)
        if w not in ids:
            ids[w]=len(words); words.append(w)
        return ids[w]
    block=[intern(prefix[r:r+k]) for r in range(0,base,k)]
    slices={}; cache={}
    for R in range(base,n,k):
        p=floor_phi_inv(R)-J
        theta=R-p-I0(p)
        assert p>2*g and p+length<=R and abs(theta)<=2*J+4
        j,o=divmod(p,k)
        first=block[j]
        second=block[j+1] if o+length>k else -1
        key=(first,second,o)
        if key not in slices:
            v=words[first][o:]
            if second>=0:
                v=v+words[second]
            slices[key]=intern(v[:length])
        q=slices[key]
        key=(q,theta,state)
        if key not in cache:
            reflected=[0]*k; rank=0
            for i,w in enumerate(words[q]):
                for h,d in enumerate(w):
                    if d is not None:
                        target=i+rank+d-theta
                        if 0<=target<k:
                            assert not reflected[target]>>h&1
                            reflected[target]|=1<<h
                rank+=w[0] is not None
            out=[]; s=state
            for r in range(k):
                s,w=step(s,((1<<(g+1))-1)^reflected[r],K)
                out.append(w)
            cache[key]=(intern(out),s)
        bid,state=cache[key]
        block.append(bid)
    return state,block,words,{"blocks":len(block),"word_ids":len(words),"slice_miss":len(slices),"transition_miss":len(cache)}

def tiny_mex_check(g=3,N=44):
    _,out=direct(N,g)
    board=[[0]*N for _ in range(N)]
    for x in range(N):
        for y in range(N):
            v={board[u][y] for u in range(x)}
            v.update(board[x][v] for v in range(y))
            v.update(board[x-t][y-t] for t in range(1,min(x,y)+1))
            h=0
            while h in v:h+=1
            board[x][y]=h
            if x<=y:
                for h in range(g+1):
                    d=out[x][h]
                    assert (board[x][y]==h)==(d is not None and y==x+I0(x)+d)
    return N*N

if __name__=="__main__":
    print("mex cells",tiny_mex_check())
    for g in (0,1,2,3):
        k=constants(g)[-1]
        n=8*k
        s,block,words,stats=compressed(n,g,k)
        ref,plain=direct(n,g)
        flat=[w for bid in block for w in words[bid]]
        assert s==ref and flat==plain
        print("g",g,"rows",n,"k",k,stats)

