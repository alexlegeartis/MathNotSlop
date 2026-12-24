from collections import Counter
from itertools import combinations_with_replacement
from math import comb, factorial, prod


def choose(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def satisfies_caps(x, caps):
    y = sorted(x, reverse=True)
    return all(sum(y[:j]) <= h for j, h in enumerate(caps, 1))


def center(s, d):
    q, r = divmod(s - 2*d, 5)
    return tuple(q + (i < r) for i in range(5))


def nonuniform_template_count(d):
    a = center(74, d)
    fewer = sum(choose(d, bin(mask).count("1")) *
                prod(a[i]+1 for i in range(5) if not (mask >> i & 1))
                for mask in range(31))
    all_positive = sum(choose(d-4*b+5, 5)-choose(d-4*b, 5)
                       for b in range(1,d//4+1))
    return fewer + all_positive


def compositions(k, n):
    if n == 1:
        yield (k,)
        return
    for i in range(k+1):
        for tail in compositions(k-i,n-1):
            yield (i,) + tail


def cap_template(x, a, d):
    y = sorted((max(0, xi-ai) for xi, ai in zip(x, a)), reverse=True)
    return sum(y[:4]) <= d


def shell_generators(s,d):
    a = center(s,d)
    return [tuple(ai+b+zi for ai,zi in zip(a,z))
            for b in range(d//4+1) for z in compositions(d-4*b,5)]


def main():
    kept = count = 0
    for x in combinations_with_replacement(range(25),5):
        if satisfies_caps(x,(24,33,41,50)):
            kept += 1
            count += 120 // prod(factorial(v) for v in Counter(x).values())
    vals = [nonuniform_template_count(d) for d in range(38)]
    assert (kept,count) == (30237,2276723)
    assert max(vals) == 2276434 and vals.index(max(vals)) == 16
    assert count-max(vals) == 289
    print("Nonuniform:", count, "versus", max(vals))
    print("Nonuniform template counts:", vals)

    rank = list(compositions(10,5))
    uniform = sum(satisfies_caps(x,(6,7,9,10)) for x in rank)
    assert (len(rank),uniform) == (1001,376)
    vals = []
    for d in range(9):
        a = center(16,d)
        gen = shell_generators(16,d)
        by_cap = [x for x in rank if cap_template(x,a,d)]
        by_shell = [x for x in rank if any(
            all(xi <= gi for xi,gi in zip(x,g)) for g in gen)]
        assert by_cap == by_shell
        vals.append(len(by_cap))
    assert vals == [145,237,306,371,370,350,210,35,1]
    print("Uniform:", uniform, "versus", max(vals))
    print("Uniform template counts:", vals)


if __name__ == "__main__":
    main()
