"""Exact proof certificate for Forge--Ramirez Alfonsin, Question (Q2)."""
from collections import Counter, defaultdict

N = 10                 # finite wires; label 10 is the line at infinity
WA = "987675849382716545362789765647538675465678978"
WB = "789876545362718976564753864275643545678978678"
P = (1, 9, 10, 8, 2, 6, 4, 5, 7, 3, 0)   # images of B labels in A
TRIA = (11, 49, 82, 152, 196, 268, 416, 608, 1030, 1537, 1792)


def replay(word):
    order = list(range(N))
    crossed = set()
    vertices = defaultdict(set)
    full = (1 << N) - 1
    prefixes = [(1 << i) - 1 for i in range(N + 1)]
    faces = set(prefixes)

    # Order reverses at the two ends. Corresponding endpoints are antipodal.
    for i in range(N):
        left, right = prefixes[i], prefixes[i + 1]
        for mask in (left, right, full ^ left, full ^ right):
            vertices[mask].add((i, N))

    assert len(word) == N * (N - 1) // 2
    for token in word:
        j = int(token) - 1
        assert 0 <= j < N - 1
        a, b = order[j:j + 2]
        assert a < b and (a, b) not in crossed
        crossed.add((a, b))
        mask = prefixes[j]
        for local in (0, 1 << a, 1 << b, (1 << a) | (1 << b)):
            vertices[mask | local].add((a, b))
        prefixes[j + 1] ^= (1 << a) | (1 << b)
        faces.add(prefixes[j + 1])
        order[j:j + 2] = b, a

    assert len(crossed) == 45 and order == list(reversed(range(N)))
    assert len(faces) == len(vertices) == 56 and set(vertices) == faces
    hist, tria = Counter(), []
    for mask, V in vertices.items():
        labels = {i for pair in V for i in pair}
        # Independent adjacency count: same affine lift or across infinity.
        other = {i for i in range(N) if (mask ^ (1 << i)) in faces}
        if (mask ^ full) in faces:
            other.add(N)
        assert len(V) == len(labels) and labels == other
        hist[len(V)] += 1
        if len(V) == 3:
            tria.append(sum(1 << i for i in labels))
    return hist, tuple(sorted(tria))


def main():
    fa, ta = replay(WA)
    fb, tb = replay(WB)
    assert fa == {3: 11, 4: 39, 5: 5, 6: 1}
    assert fb == {3: 11, 4: 38, 5: 7}
    assert ta == TRIA
    assert tuple(sorted(sum(1 << P[i] for i in range(N + 1) if m & (1 << i))
                        for m in tb)) == ta
    assert all(sum(bool(m & (1 << i)) for m in ta) == 3 for i in range(N + 1))
    print("Both words contain each of the 45 crossings exactly once.")
    print("56 faces on either side; face vectors:", dict(sorted(fa.items())), dict(sorted(fb.items())))
    print("Identical triangle supports after B-to-A relabelling:", P)
    print("Common triangle masks:", ta)


if __name__ == "__main__":
    main()
