#!/usr/bin/env python3
"""Exact witness and DIMACS generator for the Bhattacharya--Das E(6,6) problem.

Examples:
  python3 verify.py witness
  python3 verify.py solve 6
  python3 verify.py solve 7
  python3 verify.py cnf 6 > order-14-h6.cnf
  kissat order-14-h6.cnf order-14-h6.drat
  drat-trim order-14-h6.cnf order-14-h6.drat

The witness and DIMACS modes need only Python 3.  The solve mode uses
the stable C API of libz3 (shared library), rather than a Python package.
"""
import argparse
from collections import Counter
from ctypes import CDLL, c_char_p, c_int, c_uint, c_void_p
from ctypes.util import find_library
from hashlib import sha256
from itertools import combinations, product
from sys import stdout


POINTS = (
    (0, 0), (11, 0), (34, 6), (55, 26), (55, 35), (0, 11),
    (15, 2), (30, 7), (26, 12), (51, 25), (51, 29), (3, 2), (3, 7),
)


def orient(P, a, b, c):
    ax, ay = P[a]
    bx, by = P[b]
    cx, cy = P[c]
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)


def verify_witness(P=POINTS):
    V = range(len(P))
    inside = {}
    for a, b, c in combinations(V, 3):
        sign = orient(P, a, b, c)
        assert sign != 0
        inside[a, b, c] = {
            d for d in V if d not in (a, b, c)
            and sign * orient(P, a, b, d) > 0
            and sign * orient(P, b, c, d) > 0
            and sign * orient(P, c, a, d) > 0
        }
        assert len(inside[a, b, c]) <= 2
    blocking = Counter()
    six = 0
    for Q in combinations(V, 6):
        six += 1
        hits = set().union(*(inside[T] for T in combinations(Q, 3)))
        if not hits.intersection(Q):
            assert hits  # Q is in convex position but is not empty.
            blocking[len(hits)] += 1
    hull = set(V) - set().union(*inside.values())
    occupancy = Counter(map(len, inside.values()))
    print("points:", len(P), "hull:", sorted(hull))
    print("triangles:", len(inside), "min_abs_det:",
          min(abs(orient(P, *T)) for T in inside))
    print("triangle_occupancies:", sorted(occupancy.items()))
    print("six_subsets:", six, "convex_six_subsets:", sum(blocking.values()))
    print("convex_six_blockers:", sorted(blocking.items()))
    print("Witness verified.")


def build(n, h):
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
        for u, v, w in combinations(members, 3):
            F.append((-u, -v, -w))

    # Affine circuit: the four coefficients of the homogeneous
    # dependence sum to zero, so they cannot all have the same sign.
    for a, b, c, d in combinations(V, 4):
        s = (o(b, c, d), -o(a, c, d), o(a, b, d), -o(a, b, c))
        F.append(s)
        F.append(tuple(-t for t in s))

    # For pivot a, the 2 by 2 Pluecker identity for b,c,d,e
    # forbids the three signed products having a common sign.
    for a in V:
        for b, c, d, e in combinations((j for j in V if j != a), 4):
            pairs = ((o(a, b, c), o(a, d, e)),
                     (-o(a, b, d), o(a, c, e)),
                     (o(a, b, e), o(a, c, d)))
            for gamma in (-1, 1):
                for eps in product((-1, 1), repeat=3):
                    F.append(tuple(z for k, (l, r) in enumerate(pairs)
                                   for z in (-eps[k] * l, -gamma * eps[k] * r)))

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

    # No empty convex hexagon: for each six-subset Q, some point
    # of the entire set lies strictly inside some triangle of Q.
    for Q in combinations(V, 6):
        F.append(tuple(insides[T, d] for T in combinations(Q, 3)
                       for d in V if d not in T))
    return len(signs) + len(insides), F


def dimacs(F, nv):
    yield f"p cnf {nv} {len(F)}\n"
    for clause in F:
        yield " ".join(map(str, clause)) + " 0\n"


def model_check(n, h, nv, F, P):
    assert n == len(P)
    V = range(n)
    triples = tuple(combinations(V, 3))
    val = [None]
    val.extend(orient(P, a, b, c) > 0 for a, b, c in triples)
    for a, b, c in triples:
        s = orient(P, a, b, c)
        val.extend(s * orient(P, a, b, d) > 0
                   and s * orient(P, b, c, d) > 0
                   and s * orient(P, c, a, d) > 0
                   for d in V if d not in (a, b, c))
    assert len(val) == nv + 1
    for i, C in enumerate(F):
        assert any(val[abs(x)] == (x > 0) for x in C), i
    print("Integer witness satisfies every generated clause.")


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
    parser.add_argument("mode", choices=("witness", "solve", "cnf", "model"))
    parser.add_argument("hull", type=int, nargs="?", default=6)
    parser.add_argument("--order", type=int, default=14)
    args = parser.parse_args()
    if args.mode == "witness":
        verify_witness()
        return
    nv, F = build(args.order, args.hull)
    if args.mode == "model":
        model_check(args.order, args.hull, nv, F, POINTS)
        return
    if args.mode == "cnf":
        stdout.writelines(dimacs(F, nv))
        return
    H = sha256()
    for line in dimacs(F, nv):
        H.update(line.encode())
    print(f"order={args.order} hull={args.hull} variables={nv} "
          f"clauses={len(F)} SHA256={H.hexdigest()}", flush=True)
    allowed = solve(F, nv)
    print({1: "SAT", 0: "UNKNOWN", -1: "UNSAT"}[allowed], flush=True)
    if allowed != -1:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

