"""Optional exact check for Pula's Problem 1. No third-party packages needed."""

from itertools import product

F = range(3)
Q = list(product(F, repeat=4))
H = list(product(F, repeat=3))


def multiply(x, y):
    r, p, q, z = x
    s, u, v, w = y
    return ((r+s) % 3, (p+u) % 3, (q+v) % 3,
            (z+w+(r-s)*(p*v-q*u)) % 3)


def table(S, op):
    idx = {x: i for i, x in enumerate(S)}
    T = [[idx[op(x, y)] for y in S] for x in S]
    full = list(range(len(S)))
    assert all(sorted(row) == full for row in T)
    assert all(sorted(col) == full for col in zip(*T))
    assert T[0] == [row[0] for row in T] == full
    return T


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    T = table(Q, multiply)
    I = range(len(Q))
    assert all(T[i][j] == T[j][i] and Q[T[i][j]][0] == (Q[i][0]+Q[j][0]) % 3
               for i, j in product(I, repeat=2))
    for i, j, k in product(I, repeat=3):
        assert T[T[i][j]][T[k][i]] == T[i][T[T[j][k]][i]]
    print("81-element commutative loop; 531441 Moufang triples verified.")
    J = range(len(H))
    for r, s in product(F, repeat=2):
        def block(x, y):
            out = multiply((r, *x), (s, *y))
            assert out[0] == (r+s) % 3
            return out[1:]

        B = table(H, block)
        for i, j, k in product(J, repeat=3):
            assert B[B[i][j]][k] == B[i][B[j][k]]
        comm = all(B[i][j] == B[j][i] for i, j in product(J, repeat=2))
        assert comm == (r == s)
        if comm:
            assert all(block(x, y) == tuple((a+b) % 3 for a, b in zip(x, y))
                       for x, y in product(H, repeat=2))
        print(f"Block ({r},{s}): {'elementary abelian' if comm else 'nonabelian'} group")


if __name__ == "__main__":
    main()
