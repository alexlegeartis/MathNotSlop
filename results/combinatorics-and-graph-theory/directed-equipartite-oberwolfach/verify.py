"""Exact replay of the finite tables in the directed equipartite Oberwolfach note.

Python 3.10+, standard library only. The proof supplies the unbounded steps.
"""
from collections import Counter


def edges(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def seqs(text):
    return [tuple(map(int, word)) for word in text.split()]


def admissible(n, h):
    return Counter((a, b) for a in range(n) for b in range(n)
                   if a != b and min(a, b) < n-h)


def parse_phases(text):
    return [seqs(row) for row in text.strip().splitlines()]


PHASES_5_2 = parse_phases("""
23401 34120 40312 120
23401 34120 40312 120
23401 34120 40312 120
23410 34102 40321 120
32401 14320 43012 201
""")

PHASES_8_2 = parse_phases("""
32576401 63127045 54713620 76051234 40365712 27640153 154023
20461735 34670251 47526103 65713024 53107642 76352410 120453
75641302 64752031 50427613 36170425 27563140 12306754 430152
""")

FULL_10 = seqs("""
2487693150 3576982041 6940875312 9851764203 8769021534 7698130425
""")
PHASES_10_4 = [FULL_10 + row for row in parse_phases("""
103254 420531 531420
123450 430521 501234
430521 501234 123450
501234 123450 430521
521430 130524 403251
""")]


def validate_phases(n, h, matrices):
    sizes = [n]*(n-h) + [n-h]*(h-1)
    assert all([len(p) for p in row] == sizes for row in matrices)
    for matrix in matrices:
        for p in matrix:
            assert sorted(p) == list(range(len(p)))
        assert Counter((a, b) for p in matrix for a, b in enumerate(p)) == admissible(n, h)
    for col, size in enumerate(sizes):
        for a in range(size):
            b = a
            for matrix in matrices:
                b = matrix[col][b]
            assert a == b


def replay_affine(n, h, seed, t):
    def inverse(p):
        return tuple(p.index(a) for a in range(len(p)))
    assert t >= len(seed) and (t-len(seed)) % 2 == 0 and n-h < t
    extended = seed + [seed[0], [inverse(p) for p in seed[0]]] * ((t-len(seed))//2)

    def vertex(a, j, c):
        return a, (j if a >= n-h else (a+1)*j+c) % t

    arcs = Counter()
    sizes = [n]*(n-h) + [n-h]*(h-1)
    for c in range(t):
        for col, size in enumerate(sizes):
            covered = Counter()
            for a in range(size):
                u = a
                cycle = []
                for j, phase in enumerate(extended):
                    cycle.append(vertex(u, j, c))
                    u = phase[col][u]
                assert u == a and len(set(cycle)) == t
                covered.update(cycle)
                arcs.update(edges(cycle))
            assert covered == Counter((u, j) for u in range(size) for j in range(t))
    target = Counter(((a, x), (b, y)) for a, b in admissible(n, h)
                     for x in range(t) for y in range(t))
    assert arcs == target


def unpack_factors(text, width=1):
    factors = []
    for line in text.strip().splitlines():
        factor = []
        for cycle in line.split("|"):
            xs = cycle.split()
            assert all(len(x) == width for x in xs)
            factor.append([int(x) if width == 1 else tuple(map(int, x)) for x in xs])
        factors.append(factor)
    return factors


MODEL_3_5 = unpack_factors("""
00 12 03 11 22 | 01 13 21 04 20 | 02 10 23 14 24
00 11 21 03 14 | 01 22 04 12 23 | 02 13 24 10 20
00 10 21 02 23 | 01 12 20 11 24 | 03 13 04 14 22
00 13 20 03 24 | 02 14 21 12 22 | 01 11 23 04 10
00 21 01 14 20 | 03 10 22 13 23 | 02 12 24 04 11
""", width=2)


def verify_local_pentagons():
    targets = Counter()
    for i in range(3):
        for x in range(5):
            for d in range(5):
                a, b = (i, x), ((i+1)%3, (x+d)%5)
                targets[(b, a) if d == 4 else (a, b)] += 1
    arcs = Counter()
    for factor in MODEL_3_5:
        assert all(len(c) == 5 for c in factor)
        assert Counter(v for c in factor for v in c) == Counter(
            (i,x) for i in range(3) for x in range(5))
        arcs.update(e for c in factor for e in edges(c))
    assert arcs == targets


def shift(factor, k):
    return [[(i+k)%6 if i < 6 else i for i in cycle] for cycle in factor]


def incomplete_pentagon_bases():
    partial_8 = [[0,4,2],[1,5,3]]
    full_seed_8 = [[0,1,4],[2,7,5,6,3]]
    base_8 = [partial_8] + [shift(full_seed_8, k) for k in range(6)]
    partials_10 = unpack_factors("""
0 1 2 | 3 5 4
1 3 2 | 4 5 0
2 3 4 | 5 1 0
""")
    full_seeds_10 = unpack_factors("""
0 2 8 5 9 | 1 4 6 3 7
0 3 6 2 7 | 1 5 8 4 9
""")
    base_10 = partials_10 + [shift(seed, k) for k in (0,2,4) for seed in full_seeds_10]
    return base_8, base_10


def verify_pentagon_base(n, h, factors):
    assert len(factors) == n-1
    owner, graph, sizes = {}, [], []
    for i, factor in enumerate(factors):
        assert Counter(v for c in factor for v in c) == Counter(range(n-h if i < h-1 else n))
        for c in factor:
            assert len(c) in (3,5)
            k = len(sizes)
            sizes.append(len(c))
            graph.append(set())
            for a, b in edges(c):
                assert (a,b) not in owner
                if (b,a) in owner:
                    j = owner[b,a]
                    graph[k].add(j)
                    graph[j].add(k)
                owner[a,b] = k
    assert set(owner) == set(admissible(n,h))
    unseen = set(range(len(graph)))
    profiles = []
    while unseen:
        stack = [unseen.pop()]
        comp = []
        while stack:
            v = stack.pop()
            comp.append(sizes[v])
            for w in graph[v] & unseen:
                unseen.remove(w)
                stack.append(w)
        assert comp.count(3) != 1
        profiles.append((comp.count(3),comp.count(5)))
    return sorted(profiles)


FRAME_22_SEED = unpack_factors("""
10 20 31 | 11 51 40 | 21 60 41 | 12 32 61 | 22 50 62 | 30 52 42
""", width=2)[0]


def verify_frame_22():
    modulus = (7,3)
    vertices = [(i,j) for i in range(7) for j in range(3)]
    total = Counter()
    for s in vertices:
        factor = [[tuple((a+b)%p for a,b,p in zip(v,s,modulus))
                   for v in c] for c in FRAME_22_SEED]
        assert Counter(v for c in factor for v in c) == Counter(v for v in vertices if v[0]!=s[0])
        total.update(e for c in factor for e in edges(c))
    assert total == Counter((a,b) for a in vertices for b in vertices if a[0]!=b[0])


def verify_frame_14():
    base = [(1,2,3),(0,3,2),(0,1,3),(0,2,1)]
    assert Counter(e for cycle in base for e in edges(cycle)) == admissible(4,0)
    count = Counter()
    for missing, cycle in enumerate(base):
        for d in range(3):
            factor = [[(g,(z+j*d)%3) for j,g in enumerate(cycle)] for z in range(3)]
            assert Counter(v for c in factor for v in c) == Counter(
                (g,z) for g in range(4) if g != missing for z in range(3))
            count.update(e for c in factor for e in edges(c))
    assert count == Counter(((a,x),(b,y)) for a,b in admissible(4,0)
                            for x in range(3) for y in range(3))


PENTAGON_14 = [tuple(map(int, row.split())) for row in """
33 43 62 6
29 5 45 22
35 57 20 4
30 42 10 41
48 64 36 37
1 25 23 38 58
16 18 8 0 47
12 26 9 15 60
54 59 50 39 3
27 24 17 53 31
61 21 28 46 11
55 49 52 56 44
2 34 7 51 32
13 40 63 19 14
""".strip().splitlines()]


def verify_pentagon_14():
    assert [len(c) for c in PENTAGON_14] == [4]*5 + [5]*9
    assert Counter(v for c in PENTAGON_14 for v in c) == Counter(range(65))
    assert Counter((b-a)%65 for c in PENTAGON_14 for a,b in
            (edges(c) if len(c)==5 else zip(c,c[1:]))) == Counter(d for d in range(65) if d%13)


if __name__ == "__main__":
    for n,h,phase in [(5,2,PHASES_5_2), (8,2,PHASES_8_2), (10,4,PHASES_10_4)]:
        validate_phases(n,h,phase)
        for t in (7,11,13):
            replay_affine(n,h,phase,t)
        print(f"({n},{h}) phases: all {len(phase)} exact partitions and return products verified")
    verify_frame_14()
    verify_frame_22()
    print("Both directed triangle frames verified")
    verify_local_pentagons()
    base8,base10 = incomplete_pentagon_bases()
    print("(8,2) pentagon base dual components:",verify_pentagon_base(8,2,base8))
    print("(10,4) pentagon base dual components:",verify_pentagon_base(10,4,base10))
    verify_pentagon_14()
    print("All finite certificates verified")
