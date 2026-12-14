#!/usr/bin/env python3
"""Exact finite checks for the antipodal routing note. Python 3.10+, no imports outside stdlib.
Run with assertions enabled. No network, no solver and no randomization.
"""
from itertools import combinations, permutations, product

GADGETS = [
    [2,0,0,"-01 -01 -01 -01","-01 -01 -01 -01"],
    [2,0,1,"-10 -10 0-1 0-1","0-1 0-1 -10 -10"],
    [2,0,3,"-10 01- 01- -10","0-1 1-0 -10 01-"],
    [2,1,1,"0-1 0-1 -01 -01","0-1 0-1 -01 -01"],
    [2,1,2,"1-0 0-1 01- -10","0-1 10- 1-0 -01"],
    [2,1,3,"1-0 0-1 01- -10","0-1 1-0 -10 01-"],
    [2,3,3,"0-1 01- 0-1 01-","0-1 01- 0-1 01-"],
    [3,0,7,"-210 021- 10-2 -210 0-21 021- 0-21 01-2","0-21 01-2 0-21 021- 0-21 1-20 -201 021-"],
    [3,1,6,"1-02 0-12 01-2 012- 021- -012 -012 -201","0-21 1-20 -201 102- 01-2 -012 12-0 0-12"],
]


def check_gadgets():
    # A row records a prefix in the starting fiber and a suffix in its opposite.
    seen = {2: set(), 3: set()}
    for n,u,v,a,b in GADGETS:
        full = (1 << n) - 1
        arcs = [set(), set()]
        for side,words,mark in ((0,a,u), (1,b,v)):
            mids = []
            for x,w in enumerate(words.split()):
                first, last = w.split("-")
                y = x
                for stage,part in enumerate((first, last)):
                    for c in part:
                        j = int(c)
                        assert j < n
                        s = arcs[side ^ stage]
                        assert (y,j) not in s
                        s.add((y,j))
                        y ^= 1 << j
                    if stage == 0:
                        mids.append(y)
                assert y == full ^ x
            assert sorted(mids) == list(range(full + 1)) and mids[mark] == 0
        assert all(len(s)==n*(full+1) for s in arcs)
        for order in permutations(range(n)):
            def rename(x):
                return sum(((x>>i)&1)<<j for i,j in enumerate(order))
            for p,q in ((u,v),(v,u)):
                seen[n].add((rename(p),rename(q)))
    assert len(seen[2]) == 16
    # A common bit can be sent to zero using identical first/last choices.
    assert set(product(range(8), repeat=2)) == seen[3] | {
        (i,j) for i,j in product(range(8),repeat=2) if (i^j)!=7}
    print("Gadgets OK: 16 ordered pairs, 8 complementary triples; 56 triples factor.")


N = 5
U = (1 << N) - 1
VERTICES = range(1 << N)
ORDERS = list(permutations(range(N)))
DER = [p for p in permutations(range(6)) if all(i!=j for i,j in enumerate(p))]


def supports():
    # Translate one marked point to 0, then quotient by all choices of that
    # point and all permutations of the coordinates.
    renamings = [tuple(sum(((x>>j)&1)<<k for k,j in enumerate(p)) for x in VERTICES)
                 for p in ORDERS]
    seen = set()
    for subset in combinations(range(1, 1<<N), 5):
        S = (0,) + subset
        if S not in seen:
            yield S
            for x in S:
                for g in renamings:
                    seen.add(tuple(sorted(g[x^y] for y in S)))
    assert len(seen) == 169911


def options(S, order):
    # Only arcs on the freed antipodal routes are allowed. Enumerate simple
    # directed paths from each start to each potentially desired destination.
    out = [[] for _ in VERTICES]
    for x in S:
        for j in order:
            out[x].append((x^(1<<j), 1 << (N*x+j)))
            x ^= 1 << j
    result = {}
    for x in S:
        targets = {y^U: [] for y in S}
        def dfs(y, seen, arcs):
            if y in targets:
                targets[y].append(arcs)
            for z,e in out[y]:
                if not (seen >> z) & 1:
                    dfs(z, seen | (1<<z), arcs|e)
        dfs(x, 1<<x, 0)
        for y,paths in targets.items():
            result[x,y] = paths
    return result


def try_route(S, T, table):
    families = [table[x, y^U] for x,y in zip(S,T)]
    if not all(families):
        return None
    order = sorted(range(len(S)), key=lambda i: len(families[i]))
    chosen = [None]*len(S)
    def extend(i, used):
        if i == len(order):
            return True
        j = order[i]
        for p in families[j]:
            if not p & used:
                chosen[j] = p
                if extend(i+1, used|p):
                    return True
        return False
    if extend(0,0):
        return chosen


def verify(S, T, order, masks):
    # Independently reconstruct EVERY walk, including the unchanged ones,
    # from its start. Reject disconnected masks, wrong endpoints or arc reuse.
    paths = dict(zip(S, masks))
    targets = dict(zip(S,T))
    used = set()
    for x in VERTICES:
        goal = targets.get(x,x)^U
        y = x
        if x in paths:
            h = paths[x]
            while h:
                choices = [j for j in range(N) if h >> (N*y+j) & 1]
                assert len(choices) == 1
                j, = choices
                assert (y,j) not in used
                used.add((y,j))
                h ^= 1 << (N*y+j)
                y ^= 1 << j
        else:
            for j in order:
                assert (y,j) not in used
                used.add((y,j))
                y ^= 1 << j
        assert y == goal


def check_five_cube():
    cases = noextra = extra = 0
    for S in supports():
        cases += 1
        pending = [tuple(S[i] for i in p) for p in DER]
        for order in ORDERS:
            table = options(S,order)
            rem = []
            for T in pending:
                answer = try_route(S,T,table)
                if answer is None:
                    rem.append(T)
                else:
                    noextra += 1
                    verify(S,T,order,answer)
            pending = rem
            if not pending:
                break
        for T in pending:
            for order,x in product(ORDERS,VERTICES):
                if x in S:
                    continue
                X,Y = S+(x,),T+(x,)
                answer = try_route(X,Y,options(X,order))
                if answer is not None:
                    verify(X,Y,order,answer)
                    extra += 1
                    break
            else:
                raise AssertionError(("missing route",S,T))
    print("5-cube: supports, derangements, no helper, one helper:",cases,len(DER),noextra,extra)
    assert (cases, len(DER), noextra, extra) == (472, 265, 124987, 93)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_gadgets()
    check_five_cube()
