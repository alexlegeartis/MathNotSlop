"""Finite exact examples for the primitive-majorants note.  Python 3.10+.

This checks the support LP branches, a genuine gap caused by truncation,
the prime-minimum moment formula and conditional-expectation choice, and
prime tagging with repeated prime factors.  It is not an implementation
of the asymptotic approximation algorithm or evidence for its constants.
Run as "python3 check.py" with assertions enabled.  No dependencies.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, isqrt, prod


def primitive(items):
    return all(x % y and y % x for x, y in combinations(items, 2))


def powerset(items):
    items = tuple(items)
    for r in range(len(items) + 1):
        yield from combinations(items, r)


def maximum_chain_sums(weights):
    t = {}
    for n, d in sorted(weights.items()):
        t[n] = d + max((v for m, v in t.items() if n % m == 0), default=0)
    return t


def support_branches():
    # All supports, not just primitive ones.  Signs of guessed entries
    # are NOT forced positive, exactly as in the linear programs.
    n = 12
    small = set(range(2, n.bit_length()))
    for support in map(set, powerset(range(2, n + 1))):
        direct = all(v <= 2**u or v % u
                     for u in support for v in support)
        branches = any(
            support.isdisjoint(small - set(s))
            and all(v <= 2**u or v % u for u in s for v in support)
            for s in powerset(small)
        )
        assert direct == branches
    print(f"Support branches: all {2**(n-1)} subsets of [2,{n}] verified.")


def prefix_example():
    # A quota beyond 2h can genuinely change the integral optimum.
    b = (2, 3, 5, 7, 11, 13, 15)
    h = len(b)
    n = 2*h
    witness = b[:-1]
    assert primitive(witness)
    d = {m: int(m in witness) for m in range(2, n + 1)}
    assert max(maximum_chain_sums(d).values()) <= 1
    assert all(sum(d[m] for m in range(2, deadline+1)) >= i
               for i, deadline in enumerate(b, 1) if deadline <= n)
    # R_h = 1.  Exhaust all possible tuples at L=1 to rule out D_h = 1.
    assert not any(primitive(a) and all(x <= y for x, y in zip(a, b))
                   for a in combinations(range(2, b[-1] + 1), h))
    integral = witness + (17,)
    assert primitive(integral) and all(x <= 2*y for x, y in zip(integral, b))
    merged = merge([witness, tuple(range(h + 1, n + 1))], 8)
    assert all(x <= 16*y for x, y in zip(sorted(merged)[:h], b))
    print(f"Prefix {b}: R_h=1, D_h=2. The omitted quota matters.")


def clock_example():
    # A small toy block: use an explicit prime set instead of the
    # asymptotic prime interval.  This checks identities, not the tails.
    y, z = 4, 32
    P = (2, 3, 5, 7)
    lam = sum(Q(1, p) for p in P)
    W = ceil(4*lam)
    d = {n: Q(1, 3) for n in range(y+1, z+1)}
    top = maximum_chain_sums(d)
    assert max(top.values()) <= 1 and z <= 2**min(d)
    div = {n: {p for p in P if n % p == 0} for n in d}
    eligible = [n for n in d if lam/4 <= len(div[n]) <= 4*lam]
    dyadic = (8, 16, 32)
    ends = sorted({Q(0), Q(W)} | set(top.values()))
    cells = [((a+b)/2, (b-a)/W) for a, b in zip(ends, ends[1:])]
    assert sum(weight for _, weight in cells) == 1

    def survival(m, s, n, t, fixed):
        out = Q(1)
        for p in P:
            threshold = max(s * (p in div[m]), t * (p in div[n]))
            if p in fixed:
                if fixed[p] <= threshold:
                    return Q(0)
            else:
                out *= 1 - threshold / W
        return out

    def both(m, n, fixed):
        a, b = top[m]-d[m], top[m]
        c, e = top[n]-d[n], top[n]
        return (survival(m, a, n, c, fixed) - survival(m, a, n, e, fixed)
                - survival(m, b, n, c, fixed) + survival(m, b, n, e, fixed))

    groups = {x: [n for n in eligible if n <= x] for x in dyadic}
    mu = {x: sum(both(n, n, {}) for n in groups[x]) for x in dyadic}

    def formula(fixed):
        answer = Q()
        for x, group in groups.items():
            first = sum(both(n, n, fixed) for n in group)
            second = sum(both(m, n, fixed) for m in group for n in group)
            answer += 2*(second - 2*mu[x]*first + mu[x]**2)/x**2
        return answer

    def evaluate(fixed):
        chosen = [n for n in eligible
                  if top[n]-d[n] < min(fixed[p] for p in div[n]) <= top[n]]
        assert primitive(chosen)
        return sum(2*(sum(n <= x for n in chosen)-mu[x])**2/x**2
                   for x in dyadic)

    # Integrate independently over all rectangular cells of the cube.
    exact = Q()
    for box in product(cells, repeat=len(P)):
        point = dict(zip(P, (u for u, _ in box)))
        exact += prod(weight for _, weight in box) * evaluate(point)
    assert exact == formula({})

    fixed = {}
    previous = exact
    for p in P:
        values = [(formula({**fixed, p: t}), t, w) for t, w in cells]
        assert sum(val*w for val, _, w in values) == previous
        val, t, _ = min(values)
        fixed[p] = t
        assert val <= previous
        previous = val
    assert previous == evaluate(fixed)
    print(f"Clocks: exact mean over {len(cells)**len(P)} cells = {exact}; "
          f"deterministic value = {previous}.")


def merge(sets, M):
    assert all(primitive(B) for B in sets)
    X = max(max(B) for B in sets)

    def prime(n):
        return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))

    def tag_part(n):
        r = n
        for q in used:
            while r % q == 0:
                r //= q
        return n//r, r

    used, table = set(), {}
    for D in range(1, X+1):
        if tag_part(D)[1] != 1:
            continue
        fresh = (q for q in range(M*D+1, 2*M*D+1)
                 if q not in used and prime(q))
        for i in range(len(sets)):
            q = next(fresh)
            table[i, D] = q
            used.add(q)
    result = []
    for i, B in enumerate(sets):
        for n in B:
            D, r = tag_part(n)
            out = table[i, D] * r
            assert out <= 2*M*n
            result.append(out)
    assert len(set(result)) == sum(map(len, sets)) and primitive(result)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    support_branches()
    prefix_example()
    clock_example()
    # First labels for k=2 and M=8 are 11 and 13.
    repeated = (4, 22, 26, 11**2, 11*13, 13**2)
    images = merge([repeated, repeated], 8)
    print(f"Prime table: {len(images)} distinct, mutually incomparable outputs.")
