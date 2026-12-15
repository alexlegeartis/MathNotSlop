"""Exact arithmetic and complete dual census for convex pentagonal tori.

Run python3 verify.py without -O. Standard library only.
"""

from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations


if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O.")


# A row (a,b,c,d) means ax + by + cz <= d.
P = {0: (-4, 0, 2, 3), 1: (1, -2, 2, 3), 2: (1, 2, 2, 3),
     3: (0, 0, 1, 1), 4: (-5, 2, 0, 3), 5: (-4, -1, -2, 3),
     6: (0, 0, -1, 1), 7: (1, -1, -2, 3), 8: (-5, -2, 0, 3),
     9: (1, 3, -2, 3)}
Q = {0: (-12, 0, 1, 4), 1: (1, -2, 1, 2), 2: (1, 2, 1, 2),
     3: (0, 0, 1, 1), 5: (-8, -2, -1, 3), 6: (0, 0, -1, 1),
     7: (3, -3, -1, 4), 9: (5, 15, -2, 7)}


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    x, y, z = v
    return b*z - c*y, c*x - a*z, a*y - b*x


def slacks(H, p):
    return {i: row[3] - dot(row[:3], p) for i, row in H.items()}


def vertices(H):
    result = {}
    for i, j, k in combinations(H, 3):
        u, v, w = [H[a][:3] for a in (i, j, k)]
        det = dot(u, cross(v, w))
        if not det:
            continue
        p = tuple(Fr(H[i][3]*a + H[j][3]*b + H[k][3]*c, det)
                  for a, b, c in zip(cross(v, w), cross(w, u), cross(u, v)))
        vals = slacks(H, p)
        if min(vals.values()) >= 0:
            tight = ''.join(str(r) for r in sorted(vals) if not vals[r])
            assert result.setdefault(tight, p) == p
    assert len(set(result.values())) == len(result)
    return result


def check_fourteen():
    caps = {"013": (Fr(-1, 4), Fr(-5, 8), 1),
            "023": (Fr(-1, 4), Fr(5, 8), 1), "123": (1, 0, 1),
            "567": (0, -1, -1), "569": (Fr(-4, 11), Fr(5, 11), -1),
            "679": (1, 0, -1)}
    p, q = vertices(P), vertices(Q)
    assert set(p) == set(caps) | set("018 024 048 1279 178 249 458 459 578".split())
    assert set(q) == set(caps) | set("015 029 059 127 157 279".split())
    assert all(p[k] == q[k] == caps[k] for k in caps)
    planes = set()
    for H, V in [(P, p), (Q, q)]:
        for i, r in H.items():
            assert r[3] > 0
            on_plane = [V[k] for k in V if str(i) in k]
            if i in (3, 6):
                assert len(on_plane) == 3
                continue
            plane = tuple(Fr(x, r[3]) for x in r[:3])
            assert plane not in planes
            planes.add(plane)
            assert len(on_plane) == 5
            assert len({x[2] for x in on_plane if abs(x[2]) == 1}) <= 1
    assert len(planes) == 14
    s = [min(slacks(P, q[k]).values()) for k in sorted(set(q) - set(caps))]
    assert s == [Fr(1, 11), Fr(21, 233), Fr(5, 338), Fr(1, 2),
                 Fr(8, 17), Fr(46, 83)]
    print("14 faces: cap vertices agree; minimum slacks", *s)


def turns(f):
    return [f[i:] + f[:i] for i in range(len(f))]


def canonical(faces):
    """Label starting from every pointed triangle, in both orientations."""
    def encodings(G):
        D = {g[:2]: g[2:] for f in G for g in turns(f)}
        for a, b in D:
            if len(D[a, b]) != 1:
                continue
            old = [a, b, D[a, b][0]]
            H = [(0, 1, 2)]
            used = {g[:2] for g in turns(H[0])}
            while len(H) < len(G):
                u, v = min((i, j) for i, j in used if (j, i) not in used)
                new = [v, u]
                for x in D[old[v], old[u]]:
                    if x not in old:
                        old.append(x)
                    new.append(old.index(x))
                H.append(tuple(new))
                used.update(g[:2] for g in turns(H[-1]))
            yield tuple(H)
    return min(min(encodings(faces)), min(encodings([f[::-1] for f in faces])))


def cyclic_links(F):
    for i in range(10):
        link = {g[-1]: g[1] for f in F for g in turns(f) if g[0] == i}
        u = next(iter(link))
        seen = set()
        while u not in seen:
            seen.add(u)
            u = link[u]
        if len(seen) != 5:
            return False
    return True


def census(S):
    """One maximum-quadrangle root pattern. Both orders stored for diagonals."""
    limit = len(S)
    maps = Counter()

    def complete(F, n, arcs, diag, deg, qdeg, t, q):
        boundary = [(j, i) for i, j in arcs if (j, i) not in arcs]
        if not boundary:
            if t == q == 0 and min(deg) == 5 and cyclic_links(F):
                maps[canonical(F)] += 1
            return
        if len(boundary) > 3*t + 4*q:
            return
        a, b = max(boundary, key=lambda e: (deg[e[0]] + deg[e[1]], e))
        if max(deg[a], deg[b]) >= 5:
            return
        for x in range(1, min(10, n+1)):
            if x in (a, b) or deg[x] >= 5 or (b, x) in arcs or (b, x) in diag:
                continue
            n1 = max(n, x+1)
            if t and (x, a) not in arcs and (x, a) not in diag:
                f = (a, b, x)
                complete(F+[f], n1, arcs | {(a, b), (b, x), (x, a)}, diag,
                         [d+(i in f) for i, d in enumerate(deg)], qdeg, t-1, q)
            if not q or max(qdeg[a], qdeg[b], qdeg[x]) >= limit:
                continue
            if (x, a) in arcs or (a, x) in arcs or (x, a) in diag:
                continue
            for y in range(1, min(10, n1+1)):
                if y in (a, b, x) or deg[y] >= 5 or qdeg[y] >= limit:
                    continue
                if (x, y) in arcs or (x, y) in diag or (y, a) in arcs or (y, a) in diag:
                    continue
                if (b, y) in arcs or (y, b) in arcs or (b, y) in diag:
                    continue
                f = (a, b, x, y)
                complete(F+[f], max(n1, y+1),
                         arcs | {(a, b), (b, x), (x, y), (y, a)},
                         diag | {(a, x), (x, a), (b, y), (y, b)},
                         [d+(i in f) for i, d in enumerate(deg)],
                         [d+(i in f) for i, d in enumerate(qdeg)], t, q-1)

    star = [(0, i, 6+S.index(i), i%5+1) if i in S else (0, i, i%5+1)
            for i in range(1, 6)]
    E = {g[:2] for f in star for g in turns(f)}
    D = {(g[0], g[2]) for f in star if len(f) == 4 for g in turns(f)}
    counts = [sum(i in f for f in star) for i in range(10)]
    quad = [sum(i in f for f in star if len(f) == 4) for i in range(10)]
    complete(star, 6+limit, E, D, counts, quad, 5+limit, 5-limit)
    return maps


def primal(G):
    H = []
    for i in range(10):
        link = {g[1]: (g[-1], v) for v, f in enumerate(G)
                for g in turns(f) if g[0] == i}
        x = next(iter(link))
        face = ''
        for _ in range(5):
            x, v = link[x]
            face += format(v, 'x')
        H.append(face)
    return H


def sign_classes(H):
    # Merge ij and ik if H_j and H_k have a vertex outside H_i in common.
    adj = {(i, j) for i, j in combinations(range(10), 2)
           if len(set(H[i]) & set(H[j])) == 2}
    assert len(adj) == 25
    groups = [{e} for e in sorted(adj)]
    for i, f in enumerate(H):
        for v in set('0123456789abcde') - set(f):
            join = {e for e in adj if i in e and v in H[sum(e)-i]}
            hit = [c for c in groups if c & join]
            if hit:
                groups = [c for c in groups if not c & join] + [set.union(*hit)]
    return sorted(groups, key=len, reverse=True)


def check_ten():
    patterns = [(1, 2), (1, 3), (1, 2, 3), (1, 2, 4), (1, 2, 3, 4)]
    tables = [census(S) for S in patterns]
    all_maps = sorted(set().union(*tables))
    assert len(all_maps) == 6
    names = dict(zip(all_maps, 'ABCDEF'))
    for S, table, answer in zip(patterns, tables, ['F', '', 'AAAACCEE', 'DD', 'BB']):
        labels = ''.join(sorted(names[g] for g in table.elements()))
        assert labels == answer
        print("Star", S, labels or "-")
    for G, name in names.items():
        H = primal(G)
        print(name, *H)
        classes = sign_classes(H)
        assert all(len(c) == 1 for c in classes[1:])
        exc = set.union(set(), *classes[1:])
        if name in 'ABC':
            assert not exc
            continue
        assert H[:4] == ['04321', '01765', '05984', '12a87']
        assert '2' in H[4] and set('018').isdisjoint(H[4])
        assert {(0, 4), (3, 4)} <= classes[0]
        j = 6 if name == 'F' else 7
        assert '5' in H[j] and (4, j) in exc
        if name != 'F':
            assert exc == {(4, 7)}
            continue
        perm = {a: b for c in ('02bd9', '1aec5', '43678') for a, b in zip(c, c[1:]+c[:1])}
        rho = [4, 3, 0, 7, 8, 6, 1, 5, 9, 2]
        for i, f in enumerate(H):
            g = ''.join(perm[x] for x in f)
            assert g in turns(H[rho[i]]) + turns(H[rho[i]][::-1])
        e = (4, 6)
        for _ in range(5):
            exc.remove(e)
            e = tuple(sorted(rho[i] for i in e))
        assert not exc and e == (4, 6)
        print("All sign classes and exceptional orbits checked.")


if __name__ == "__main__":
    check_fourteen()
    check_ten()
