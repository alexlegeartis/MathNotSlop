#!/usr/bin/env python3
"""Finite orientation verifier for Bhattacharya--Das's F(6,7).
Run python3 verify.py atlas, python3 verify.py solve, or
python3 verify.py cnf > f67.cnf.  The SAT mode uses libz3.
"""
import argparse
from collections import Counter
from ctypes import CDLL, c_char_p, c_int, c_uint, c_void_p
from ctypes.util import find_library
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from sys import stdout


LOCAL = [[21,23,29,30],[21,-29,-30],[30,-31],[-21,-23,30],[-20,-31],[-20,21]]
LOCAL_TRIPLES = tuple(combinations(range(7), 3))


def ordered_label(triples, a, b, c):
    sign = -1 if ((a > b) + (a > c) + (b > c)) % 2 else 1
    return sign * triples[tuple(sorted((a, b, c)))]


def consistency(n, triples):
    V = tuple(range(n))
    def o(a,b,c): return ordered_label(triples,a,b,c)
    for a,b,c,d in combinations(V,4):
        s=(o(b,c,d),-o(a,c,d),o(a,b,d),-o(a,b,c))
        yield s
        yield tuple(-t for t in s)
    for a in V:
        for b,c,d,e in combinations((j for j in V if j != a),4):
            pairs=((o(a,b,c),o(a,d,e)),(-o(a,b,d),o(a,c,e)),
                   (o(a,b,e),o(a,c,d)))
            for gamma in (-1,1):
                for eps in product((-1,1),repeat=3):
                    yield tuple(z for k,(l,r) in enumerate(pairs)
                                for z in (-eps[k]*l,-gamma*eps[k]*r))


def local_pseudotriangle(word):
    dec={t:j+1 for j,t in enumerate(LOCAL_TRIPLES)}
    def o(a,b,c):
        z=ordered_label(dec,a,b,c)
        return wordsign(word,z)
    for q in permutations(range(3,7)):
        for a,b in combinations_with_replacement(range(5),2):
            cyc=(0,)+q[:a]+(1,)+q[a:b]+(2,)+q[b:]
            if any(o(cyc[i-1],cyc[i],cyc[(i+1)%7]) != (cyc[i]<3)
                   for i in range(7)):
                continue
            cross=False
            for i in range(6):
                a,b=cyc[i],cyc[i+1]
                for j in range(i+2,7):
                    if not i and j==6: continue
                    c,d=cyc[j],cyc[(j+1)%7]
                    if o(a,b,c)!=o(a,b,d) and o(c,d,a)!=o(c,d,b):
                        cross=True
                        break
                if cross: break
            if not cross: return True
    return False


def wordsign(word,literal):
    return bool(word & (1 << (abs(literal)-1))) == (literal > 0)


def atlas():
    triples={t:i+1 for i,t in enumerate(LOCAL_TRIPLES)}
    fixed={triples[(0,1,2)]:True}
    for p in range(3,7):
        fixed[triples[(0,1,p)]]=True
        fixed[triples[(0,2,p)]]=False
        fixed[triples[(1,2,p)]]=True
    for a,b in combinations(range(3,7),2):
        fixed[triples[(0,a,b)]]=True
    free=[x for x in range(1,36) if x not in fixed]
    assert len(free)==16
    base=sum(1<<(x-1) for x,v in fixed.items() if v)
    clauses=[]
    for row in consistency(7,triples):
        if any(x in fixed and fixed[x] or x<0 and -x in fixed and not fixed[-x]
               for x in row): continue
        row=[x for x in row if abs(x) not in fixed]
        mask=sum(1<<(abs(x)-1) for x in row)
        value=sum(1<<(abs(x)-1) for x in row if x<0)
        clauses.append((mask,value))
    total=good=bad=0
    table_digest=sha256()
    for z in range(1<<16):
        word=base|sum(1<<(x-1) for i,x in enumerate(free) if z>>i&1)
        if any(word&mask==value for mask,value in clauses): continue
        total+=1
        pseudo=local_pseudotriangle(word)
        table_digest.update(f"{word:035b}:{int(pseudo)}\n".encode())
        all_six=all(any(wordsign(word,l) for l in row) for row in LOCAL)
        assert pseudo != all_six, (word,pseudo,all_six)
        good+=pseudo
        bad+=not pseudo
    assert (total,good,bad)==(268,174,94)
    print("Local atlas: 268 necessary patterns; 174 have a seven-vertex")
    print("pseudo-triangle, 94 do not. All six necessary clauses verified.")
    print("Local atlas SHA256:", table_digest.hexdigest())


def build(n=16, h=5):
    """Return a necessary CNF for an n-point counterexample with h hull points."""
    V = tuple(range(n))
    triples = tuple(combinations(V, 3))
    signs = {T: j + 1 for j, T in enumerate(triples)}
    insides = {
        key: j + len(triples) + 1
        for j, key in enumerate((T, d) for T in triples for d in V if d not in T)
    }

    def o(a, b, c):
        parity = ((a > b) + (a > c) + (b > c)) % 2
        q = signs[tuple(sorted((a, b, c)))]
        return -q if parity else q

    def inside(a, b, c, d):
        return insides[tuple(sorted((a, b, c))), d]

    F = []
    total_vars = len(signs) + len(insides)

    # Oriented determinants test strict triangle containment.
    # The membership variable is true iff all three side signs
    # equal the orientation of the triangle.
    for a, b, c in triples:
        s = o(a, b, c)
        members = []
        for d in V:
            if d in (a, b, c):
                continue
            w = inside(a, b, c, d)
            members.append(w)
            sides = (o(a, b, d), o(b, c, d), o(c, a, d))
            for t in sides:
                F.append((-w, -s, t))
                F.append((-w, s, -t))
            F.append((w, -s, *(-t for t in sides)))
            F.append((w, s, *sides))
        # One-way sequential lower counts for the preceding prefix.
        # A fifth true member is impossible.
        prev={}
        for item in members[:-1]:
            cur={}
            for j in range(1,min(len(prev)+1,4)+1):
                total_vars+=1
                cur[j]=total_vars
                if j==1: F.append((-item,cur[j]))
                if j in prev: F.append((-prev[j],cur[j]))
                if j-1 in prev: F.append((-item,-prev[j-1],cur[j]))
            if 4 in prev: F.append((-item,-prev[4]))
            prev=cur
        F.append((-members[-1],-prev[4]))

    F.extend(consistency(n,signs))

    # Symmetry choice: hull 0,...,h-1 in CCW order; interiors in
    # ascending angular order from hull vertex 0.
    for a, b, c in combinations(range(h), 3):
        F.append((o(a, b, c),))
    for a in range(h):
        for d in range(h, n):
            F.append((o(a, (a + 1) % h, d),))
    for a, b in combinations(range(h, n), 2):
        F.append((o(0, a, b),))

    # Each fan from a hull vertex partitions the polygon into triangles.
    for a in range(h):
        for d in range(h, n):
            sectors = tuple(inside(a, (a + j) % h, (a + j + 1) % h, d)
                            for j in range(1, h - 1))
            F.append(sectors)
            for u, v in combinations(sectors, 2):
                F.append((-u, -v))

    # No convex hexagon: some triangle in Q contains another label of Q.
    for Q in combinations(V, 6):
        F.append(tuple(insides[T, d] for T in combinations(Q, 3)
                       for d in Q if d not in T))

    # Each of the ten hull triangles belongs to a hull triangulation.
    # That triangulation has three triangles containing 11 interiors total.
    # The other two have at most four each, so each contains at least three.
    for a,b,c in combinations(range(h),3):
        members=[inside(a,b,c,d) for d in range(h,n)]
        F.extend(combinations(members,len(members)-2))
        if a: continue
        # The labels already sort the four interiors angularly at vertex 0.
        for D in combinations(range(h,n),4):
            guard=[-inside(a,b,c,d) for d in D]
            lab=(a,b,c,*D)
            for row in LOCAL:
                F.append(tuple(guard+[ (1 if l>0 else -1) *
                        o(*(lab[q] for q in LOCAL_TRIPLES[abs(l)-1])) for l in row]))
    return total_vars, F


def dimacs(F, nv):
    yield f"p cnf {nv} {len(F)}\n"
    for clause in F:
        yield " ".join(map(str, clause)) + " 0\n"


def solve(F, nv):
    path = find_library("z3")
    if path is None:
        raise SystemExit("Cannot find libz3; use DIMACS mode with a SAT solver.")
    z3 = CDLL(path)
    p = c_void_p
    ptr = p * max(map(len, F))
    functions = (
        ("Z3_mk_config", p, []),
        ("Z3_mk_context", p, [p]),
        ("Z3_del_config", None, [p]),
        ("Z3_mk_tactic", p, [p, c_char_p]),
        ("Z3_mk_solver_from_tactic", p, [p, p]),
        ("Z3_solver_inc_ref", None, [p, p]),
        ("Z3_mk_int_symbol", p, [p, c_int]),
        ("Z3_mk_bool_sort", p, [p]),
        ("Z3_mk_const", p, [p, p, p]),
        ("Z3_mk_not", p, [p, p]),
        ("Z3_mk_or", p, [p, c_uint, p]),
        ("Z3_solver_assert", None, [p, p, p]),
        ("Z3_solver_check", c_int, [p, p]),
        ("Z3_solver_dec_ref", None, [p, p]),
        ("Z3_del_context", None, [p]),
    )
    for name, result, args in functions:
        f = getattr(z3, name)
        f.restype = result
        f.argtypes = args
    config = z3.Z3_mk_config()
    ctx = z3.Z3_mk_context(config)
    z3.Z3_del_config(config)
    s = z3.Z3_mk_solver_from_tactic(ctx, z3.Z3_mk_tactic(ctx, b"sat"))
    z3.Z3_solver_inc_ref(ctx, s)
    b = z3.Z3_mk_bool_sort(ctx)
    nodes = [None] + [z3.Z3_mk_const(ctx, z3.Z3_mk_int_symbol(ctx, i), b)
                      for i in range(1, nv + 1)]
    neg = [None] + [z3.Z3_mk_not(ctx, t) for t in nodes[1:]]
    buf = ptr()
    for clause in F:
        if len(clause) == 1:
            x, = clause
            disj = nodes[x] if x > 0 else neg[-x]
        else:
            for j, x in enumerate(clause):
                buf[j] = nodes[x] if x > 0 else neg[-x]
            disj = z3.Z3_mk_or(ctx, len(clause), buf)
        z3.Z3_solver_assert(ctx, s, disj)
    result = z3.Z3_solver_check(ctx, s)
    z3.Z3_solver_dec_ref(ctx, s)
    z3.Z3_del_context(ctx)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("atlas", "solve", "cnf"))
    args = parser.parse_args()
    if args.mode == "atlas":
        atlas()
        return
    nv, F = build()
    if args.mode == "cnf":
        stdout.writelines(dimacs(F, nv))
        return
    H = sha256()
    for line in dimacs(F, nv):
        H.update(line.encode())
    print(f"order=16 hull=5 variables={nv} "
          f"clauses={len(F)} SHA256={H.hexdigest()}", flush=True)
    allowed = solve(F, nv)
    print({1: "SAT", 0: "UNKNOWN", -1: "UNSAT"}[allowed], flush=True)
    if allowed != -1:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

