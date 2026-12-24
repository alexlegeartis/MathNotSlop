from collections import Counter

A, B = 1271, 1000
assert 3*A**8 - 4*A**7*B + B**8 < 0
assert 4*(A-B) > B and A**3 > 2*B**3
assert A**6 > 4*B**6 and A**10 > 11*B**10
powers_A = tuple(A**k for k in range(257))
powers_B = tuple(B**k for k in range(257))
tally = Counter()
extensions = Counter()
exception = []

def verify(ideals, predecessors, t):
    n, N = len(predecessors), len(ideals)
    d = tuple(sorted(2*sum((I >> a) & 1 for I in ideals)-N
                     for a in range(n)))
    score = sum(powers_A[N+x]*powers_B[N-x] for x in d)
    score -= n*powers_A[N]*powers_B[N]
    sign = (score > 0) - (score < 0)
    tally[sign] += 1
    extensions[t, n] += 1
    if sign == 0:
        assert t == n
    if sign < 0:
        assert predecessors == (0, 0, 0, 7)
        assert N == 9 and d == (-7, 1, 1, 1)
        exception.append(predecessors)

def extend(ideals, n, D):
    return ideals + tuple(I | (1 << n) for I in ideals if I & D == D)

def general(ideals, predecessors, t):
    n = len(predecessors)
    if (t == 2 and n <= 7) or (t == 3 and n <= 5):
        verify(ideals, predecessors, t)
    if n == 7 or t > 3 or (t == 3 and n == 5):
        return
    for D in ideals:
        nt = t + (D == 0)
        if nt <= 3:
            general(extend(ideals, n, D), predecessors + (D,), nt)

def unique_minimum(ideals, predecessors):
    n = len(predecessors)
    if n >= 2:
        verify(ideals, predecessors, 1)
    if n == 10 or len(ideals) == 11:
        return
    for D in ideals:
        if D:
            new_ideals = extend(ideals, n, D)
            if len(new_ideals) <= 11:
                unique_minimum(new_ideals, predecessors + (D,))

general((0,), (), 0)
unique_minimum((0, 1), (0,))
assert tally == {-1: 1, 0: 2, 1: 30241}, tally
assert exception == [(0, 0, 0, 7)]
assert tuple(extensions[1,n] for n in range(2,11)) == (1,2,7,33,77,70,32,8,1)
assert tuple(extensions[2,n] for n in range(2,8)) == (1,4,21,159,1752,27933)
assert tuple(extensions[3,n] for n in range(3,6)) == (1,11,131)
print("30,244 exact checks; the known extremal star is the sole negative at w.")
