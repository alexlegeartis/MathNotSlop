"""Necessary-condition search for embedded hexagonal tori, Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import gzip
import json


D = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
O = (0, 0)


def plus(u, v):
    return u[0]+v[0], u[1]+v[1]


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def dist(u):
    x,y = u
    return max(abs(x),abs(y),abs(x-y))


def ball(k):
    return [p for p in product(range(-k,k+1),repeat=2) if dist(p)<=k]


def lattices():
    # No short periods, one independent short period, two such periods.
    yield (20,0),(0,20)
    for v in ball(7):
        if dist(v)>=3:
            yield v, ((0,100) if v[0] else (100,0))
    for w in range(1,50):
        for h in range(1,49//w+1):
            for b in range(w):
                yield (w,0),(b,h)


def maps():
    transforms = []
    for a,b in product(range(6),(-1,1)):
        (u,v),(s,t) = D[a], D[(a+2*b)%6]
        transforms.append({(x,y):(u*x+s*y,v*x+t*y) for x,y in ball(7)})
    seen = set()
    for a,b in lattices():
        A = abs(det(a,b))
        def lab(p):
            return det(p,b)%A, det(a,p)%A
        P = [v for v in ball(7) if lab(v)==O]
        if any(0<dist(u)<3 for u in P):
            continue
        sig = min(tuple(sorted(T[v] for v in P)) for T in transforms)
        if sig in seen:
            continue
        seen.add(sig)
        yield a,b


def patches():
    # The first k labels are nonconvex faces. Missing directions are -1.
    # Store both in-patch adjacency and all periods of norm <= 4 in
    # the same oriented coordinates. Repetition is harmless.
    seen=set();done=set()
    for a,b in maps():
        A=abs(det(a,b))
        def lab(p):
            return det(p,b)%A, det(a,p)%A
        periods=tuple(sorted(v for v in ball(4) if lab(v)==O))
        def periods2(s,t):
            return tuple(sorted((x,y) for x,y in ball(4) if lab((x*D[s][0]+y*D[(s+2*t)%6][0],x*D[s][1]+y*D[(s+2*t)%6][1]))==O))
        trans={(s,t):periods2(s,t) for s,t in product(range(6),(-1,1))}
        lifts={lab(v):v for v in ball(3)}
        rings={v:tuple(lab(plus(p,d)) for d in D) for v,p in lifts.items()}
        near=sorted(set(map(lab,ball(2)))-{O})
        for k in (2,3):
            for others in combinations(near,k-1):
                X=(O,)+others
                row=tuple(rings[v] for v in X)
                layers=tuple(dict.fromkeys(X+sum(row,())))
                partial=tuple(tuple(layers.index(x) if x in layers else -1 for x in rings[v]) for v in layers)
                if (k,partial,periods) in seen:continue
                seen.add((k,partial,periods))
                candidates=[]
                for first in permutations(X):
                    for s,t in product(range(6),(1,-1)):
                        J=[(s+t*j)%6 for j in range(6)]
                        V=list(dict.fromkeys(list(first)+[rings[x][j] for x in first for j in J]))
                        idx={v:i for i,v in enumerate(V)}
                        r=tuple(tuple(idx.get(rings[v][j],-1) for j in J) for v in V)
                        candidates.append((r,trans[s,t]))
                key=k,min(candidates)
                if key not in done:
                    done.add(key)
                    yield k,key[1][0],(a,b,X,key[1][1])


def cycles(r):
    return tuple(zip(r,r[1:]+r[:1]))


def triple(a,b,c):
    return tuple(sorted((a,b,c)))


def orient(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))


def corners(r):
    return {triple(i,j,k):orient((i,j,k))
            for i,L in enumerate(r) for j,k in cycles(L) if min(j,k)>=0}


def null_cycle(r,m,periods):
    graph=set()
    for t,i in m.items():
        e=tuple(j for j in t if j!=i)
        graph.symmetric_difference_update({e})
    w=O
    while graph:
        a,b=graph.pop()
        w=plus(w,D[r[a].index(b)])
        while b!=a:
            e=next(e for e in graph if b in e)
            graph.remove(e)
            c=e[0]+e[1]-b
            w=plus(w,D[r[b].index(c)])
            b=c
    return w[0]%2==0 and w[1]%2==0 and (w[0]//2,w[1]//2) in periods


def patterns(k,r,periods):
    # Return the possible sets of reflex corners and the signs of all edges in the patch.
    options=[]
    for i in range(k):
        table={}
        for count in (1,2,3):
            for indices in combinations(range(6),count):
                ts=[triple(i,r[i][j-1],r[i][j]) for j in indices]
                mask=0
                for j in indices:mask^=(1<<r[i][j-1])|(1<<r[i][j])
                table.setdefault(mask,[]).append(ts)
        options.append(table)
    if k==2:
        options.append({0:[()]})
    A,B,C=options
    for u,a in A.items():
        for v,b in B.items():
            for g in product(a,b,C.get(u^v,())):
                m={t:i for i,S in enumerate(g) for t in S}
                if len(m)!=sum(map(len,g)):continue
                # The total turning angle at the reflex corners of a face with 1 or 3
                # reflex corners is < pi. See the proof for the height test.
                if not any(len(S)==2 for S in g):continue
                if not null_cycle(r,m,periods):continue
                sig=propagate(k,r,m)
                if sig is not None:
                    yield m,sig


def propagate(k,r,m):
    s={(0,r[0][0]):1}
    queue=[(0,0)]
    for i,start in queue:
        a=r[i][start]
        x=s[i,a]
        for h in range(1,7):
            b=r[i][(start+h)%6]
            t=triple(i,a,b)
            if t in m and m[t]!=i:x=-x
            if b>=0:
                if (i,b) in s and s[i,b]!=x:return
                s[i,b]=x
                if (b,i) in s and s[b,i]!=x:return
                if not any(j==b for j,_ in queue):
                    queue.append((b,r[b].index(i)))
                s[b,i]=x
            a=b
    assert len(queue)==len(r)
    # Two convex neighbors sharing an edge are on the same side of this face plane.
    for i,L in enumerate(r):
        for a,b in combinations((q for q in L if q>=k),2):
            if b in r[a] and s[i,a]!=s[i,b]:return
    return s


class Signs:
    def __init__(self,k,r,m,s):
        self.k,self.r,self.m,self.s=k,r,m,s
        self.n=len(r)
        self.t={u:orient0*(-1 if u in m else 1) for u,orient0 in corners(r).items()}
        self.cs=[]
        self.add=self.cs.append
        self.vars={}

    def new(self,key):
        return self.vars.setdefault(key,1+len(self.vars))

    def chi(self,*t):
        assert len(t)==len(set(t)) in (3,4)
        return orient(t)*self.new(tuple(sorted(t)))

    def conjunction(self,*t):
        if len(t)==1:return t[0]
        key=('and',)+t
        if key in self.vars:return self.vars[key]
        a=self.new(key)
        for p in t:self.add([-a,p])
        self.add([a]+[-p for p in t])
        return a

    def normals(self):
        # Positive orientation at all ordinary corners; negative at all reflex corners.
        for t,b in self.t.items():self.add([self.chi(*t)*b])
        # The signed projected normals at the edges of a convex face occur in cyclic order.
        for i in range(self.k,self.n):
            for inds in combinations([x for x in self.r[i] if x>=0],3):
                u=[self.chi(i,x,y)*self.s[i,x]*self.s[i,y] for x,y in cycles(inds)]
                for a,b in combinations(u,2):self.add([a,b])
        # One full turn around each directed polygon, tested by a ray just after edge 0.
        for i,L in enumerate(self.r):
            if -1 in L:continue
            def ray(x):
                return self.chi(i,L[0],x)*self.s[i,L[0]]*self.s[i,x]
            total=0
            terms=[]
            for a,b in cycles(L):
                w=-1 if triple(i,a,b) in self.m else 1
                turn=self.s[i,a]*self.s[i,b]*w
                if a==L[0]:total+=int(turn==1)
                elif b==L[0]:total-=int(turn==-1)
                else:terms.append((turn,self.conjunction(-turn*ray(a),turn*ray(b))))
            for bits in product((0,1),repeat=len(terms)):
                if total+sum(t*z for z,(t,_) in zip(bits,terms))!=1:
                    self.add([-a if z else a for z,(_,a) in zip(bits,terms)])

    def cover(self):
        # A mixed normal triangle must contain each of the test directions.
        for q in range(self.n):
            T=[];neg=[];pos=[]
            for t in self.m:
                if q not in t:
                    a=[self.t[t]*self.chi(q,u,v) for u,v in cycles(t)]
                    neg.append(self.conjunction(*[-h for h in a]))
                    pos.append(self.conjunction(*a))
                else:
                    x,y=sorted(set(t)-{q})
                    if self.t[t]*orient((q,x,y))>0:x,y=y,x
                    T.append((x,y))  # det(q,x,y) is negative
            self.add(neg)
            if not T:
                self.add(pos)
                continue
            for h in sorted(set().union(*map(set,T))):
                for sign,side in [(1,1),(1,-1),(-1,0)]:
                    # Endpoint directions from either side and their antipodes.
                    row=pos[:]
                    for x,y in T:
                        if h in (x,y):
                            if sign==1 and (x==h)==(side==1):break
                        else:
                            row.append(self.conjunction(-sign*self.chi(q,x,h),
                                                        -sign*self.chi(q,h,y)))
                    else:self.add(row)

    def grassmann(self,common,others):
        # chi(ab)chi(cd), -chi(ac)chi(bd), chi(ad)chi(bc) cannot all have equal signs.
        for a,b,c,d in combinations(others,4):
            c0=self.plane
            pairs=((c0(*common,a,b),c0(*common,c,d)),
                   (-c0(*common,a,c),c0(*common,b,d)),
                   (c0(*common,a,d),c0(*common,b,c)))
            for u,v,w in product((-1,1),repeat=3):
                x=[u*pairs[0][0],v*pairs[1][0],w*pairs[2][0]]
                y=[u*pairs[0][1],v*pairs[1][1],w*pairs[2][1]]
                self.add(x+y)
                self.add(x+[-a for a in y])



    def plane(self,*u):
        # Last slot corresponds to the positive homogeneous coordinate.
        return self.chi(*u[:3]) if u[-1]==self.n else self.chi(*u)

    def side(self,t,h):
        v=tuple(sorted(t))
        return self.t[v]*self.chi(*v,h)

    def support(self):
        for t in self.t:
            for i in t:
                if i<self.k:continue
                for h in self.r[i]:
                    if h>=0 and h not in t:
                        self.add([-self.s[i,h]*self.side(t,h)])

    def simple(self):
        for i in range(self.k):
            r=self.r[i]
            for u,v in combinations(range(6),2):
                if v-u not in (2,3,4):continue
                a,b,c=r[u-1],r[u],r[(u+1)%6]
                d,e,f=r[v-1],r[v],r[(v+1)%6]
                m=self.side((i,a,b),e);n=self.side((i,b,c),e)
                y=self.side((i,d,e),b);z=self.side((i,e,f),b)
                for p,q in product((-1,1),repeat=2):
                    self.add([p*m,-p*n,q*y,-q*z])


    def stages(self):
        self.normals()
        self.cover()
        yield 'coverage'
        for i in range(self.n):
            self.grassmann((i,),[x for x in range(self.n) if x!=i])
            yield 'normal GP'
        self.support()
        yield 'support'
        self.simple()
        yield 'simple'
        for i,j in combinations(range(self.n),2):
            self.grassmann((i,j),[x for x in range(self.n+1) if x!=i and x!=j])
            yield 'affine GP'


def exceptional(k,r,m,s):
    """Exactly the local pattern treated by the geometric argument."""
    if k!=3 or r[:3]!=((3,4,5,6,7,8), (5,9,10,11,12,6), (10,13,3,8,14,11)):
        return False
    W = {(0,3,8):0, (0,5,6):0, (1,5,6):1, (1,10,11):1, (2,3,8):2, (2,10,11):2}
    bad={(3,8),(5,6),(10,11)}
    return m==W and all((v==-1)==(tuple(sorted(e)) in bad) for e,v in s.items())


def cases():
    P=Counter()
    for k,r,rep in patches():
        P[k]+=1
        for m,s in patterns(k,r,rep[-1]):
            yield None if exceptional(k,r,m,s) else Signs(k,r,m,s)
    assert P=={2:146,3:985}


def prove(case):
    """Generate RUP steps. PySAT is used only here, not for verification."""
    from pysat.solvers import Solver
    with Solver(name='g4') as z:
        old=0
        for j,_ in enumerate(case.stages()):
            z.append_formula(case.cs[old:])
            old=len(case.cs)
            if not z.solve():
                break
        else:
            raise ValueError("unexpected survivor")
    with Solver(name='g4',with_proof=True,bootstrap_with=case.cs) as proof:
        if proof.solve():
            raise ValueError("non-reproducible UNSAT")
        rows=[list(map(int,s.split()[:-1])) for s in proof.get_proof() if not s.startswith("d")]
    return j,[row for row in rows if row]


def generate(path):
    with gzip.open(path,'wt') as f:
        for case in cases():
            if case:
                print(json.dumps(prove(case),separators=(',',':')),file=f)


class RUP:
    """Unit propagation with two watched literals, ignoring deletions."""
    def __init__(self,clauses):
        from collections import defaultdict
        self.watch=defaultdict(list)
        self.units=[]
        for c in clauses:
            if not c:
                self.units=[1,-1]
                return
            self.add(c)

    def add(self,c):
        assert c
        if len(c)==1:
            self.units.append(c[0])
        else:
            self.watch[c[0]].append(c)
            self.watch[c[1]].append(c)

    def conflict(self,clause):
        # The query starts by setting each literal of clause to false.
        queue=self.units+[-x for x in clause]
        true=set()
        for x in queue:
            if -x in true:
                return True
            if x in true:
                continue
            true.add(x)
            rows=self.watch[-x]
            i=0
            while i<len(rows):
                c=rows[i]
                if c[0]==-x:
                    c[0],c[1]=c[1],c[0]
                assert c[1]==-x
                if c[0] in true:
                    i+=1
                    continue
                for j in range(2,len(c)):
                    if -c[j] not in true:
                        # Move watch from c[1] to c[j]. The previous
                        # watch remains valid after this query too.
                        c[1],c[j]=c[j],c[1]
                        rows[i]=rows[-1];rows.pop()
                        self.watch[c[1]].append(c)
                        break
                else:
                    # Every literal other than c[0] is false.
                    queue.append(c[0])
                    i+=1
        return False


def check():
    assert __debug__ and len(list(maps()))==159
    count=Counter()
    with gzip.open(Path(__file__).with_name("proofs.jsonl.gz"),"rt") as f:
        for case in cases():
            if case is None:
                count["geometric"]+=1
                continue
            stage,proof=json.loads(next(f))
            for j,target in enumerate(case.stages()):
                if j==stage:
                    break
            else:
                raise ValueError("bad stage")
            rup=RUP(case.cs)
            for c in proof:
                assert c and all(type(x) is int and 1<=abs(x)<=len(case.vars) for x in c)
                assert rup.conflict(c)
                rup.add(c)
            assert rup.conflict([])
            count[target]+=1
        assert f.read()==''
    print(dict(count))
    assert count=={"coverage":1473, "normal GP":681, "simple":21,
                   "affine GP":7, "geometric":6}


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    check()

