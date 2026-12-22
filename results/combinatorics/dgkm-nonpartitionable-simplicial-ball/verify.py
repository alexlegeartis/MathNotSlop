from itertools import combinations
import sys


def faces(facets):
    return {frozenset(s) for f in facets for k in range(len(f)+1)
            for s in combinations(f, k)}


def fvec(fs, dim):
    return tuple(sum(len(f) == k for f in fs) for k in range(dim+2))


def make_half():
    H, E = [], []
    for i in range(3):
        j, k = (i+1) % 3, (i-1) % 3

        def slot(s):
            return tuple(x if x in "5c" else x + str(i) for x in s)

        H += [slot(s) for s in (
            "5c1a", "51a9", "149a", "1589", "1489",
            "1458", "1457", "4578"
        )]
        H += [("5", "c", f"a{i}", f"1{j}")]
        path = (f"a{k}", "c", f"a{i}", f"4{i}", f"7{i}")
        for u, v in zip(path, path[1:]):
            H += [(f"1{i}", f"b{i}", u, v)]
            E += [(f"b{i}", u, v)]
        E += [slot("478")]
    return H, E


H, E = make_half()
HF, EF = faces(H), faces(E)
shared = {v for f in E for v in f}
assert {f for f in HF if f <= shared} == EF
left = [tuple(v if v in shared else "L"+v for v in f) for f in H]
right = [tuple(v if v in shared else "R"+v for v in f) for f in H]
assert faces(left) & faces(right) == EF
B = left + right
assert fvec(HF, 3) == (1, 23, 82, 99, 39)
assert fvec(EF, 2) == (1, 16, 30, 15)
assert fvec(faces(B), 3) == (1, 30, 134, 183, 78)
print("H:", fvec(HF, 3), "E:", fvec(EF, 2), "B:", fvec(faces(B), 3))
print("Induced disk and exact intersection: PASS")
if "--facets" in sys.argv:
    for f in B:
        print(" ".join(f))

