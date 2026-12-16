from math import gcd, isqrt, prod

P = (2, 3, 11, 17, 101, 157, 1979, 10093, 16879)
N = 5998279018951962402
assert all(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)) for p in P)
assert len(P) == len(set(P))
assert prod(P) == N and 1 + sum(N // p for p in P) == N

# Wang, Theorem 10.1: Pocklington with fully factored M - 1.
M = N + 1
assert pow(3, N, M) == 1
assert all(gcd(pow(3, N // p, M) - 1, M) == 1 for p in P)
assert 1 < 29 < N - 1 and N - 1 == 29 * 206837207550067669
print("Identity, primality certificate, and composite neighbor verified.")
