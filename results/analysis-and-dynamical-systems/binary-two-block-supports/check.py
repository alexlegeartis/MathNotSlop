"""Finite checks for the binary two-block support theorem (standard library)."""
from itertools import product


def transition(rows, full, state, bit):
    targets = 0
    while state:
        one = state & -state
        row = rows[one.bit_length() - 1]
        targets |= row if bit == '1' else (full ^ row)
        state ^= one
    return targets


def shortest(rows):
    full = (1 << len(rows)) - 1
    seen, queue = {full}, [(full, '')]
    for state, prefix in queue:
        for bit in '01':
            new = transition(rows, full, state, bit)
            if new == 0:
                return prefix + bit
            if new not in seen:
                queue.append((new, prefix + bit))
                seen.add(new)
    return None


def allowed(word):
    for a, b in [('0', '1'), ('1', '0')]:
        n = len(word)
        if word == a * n:
            return True
        k = n // 2
        if word in [a * k + b + a * k, a + (b + a) * k]:
            return True
    return False


def check_language(rows, forbidden):
    """Explore the product with the exact single-pattern avoidance automaton."""
    full = (1 << len(rows)) - 1
    if forbidden is None:
        assert shortest(rows) is None
        return
    assert allowed(forbidden)
    prefixes = [forbidden[:i] for i in range(len(forbidden))]
    seen, queue = {(full, '')}, [(full, '')]
    for state, prefix in queue:
        for bit in '01':
            new = transition(rows, full, state, bit)
            trial = prefix + bit
            assert (new == 0) == (trial == forbidden), (rows, state, trial)
            if new:
                tail = max((p for p in prefixes if trial.endswith(p)), key=len)
                if (new, tail) not in seen:
                    seen.add((new, tail))
                    queue.append((new, tail))


def check():
    for m in range(1, 6):
        rows = [sum((min(i, j) % 2) << j for j in range(m)) for i in range(m)]
        check_language(rows, '1' + '01' * (m - 1))
        chain_rows = [1] + [1 << (i + 1) for i in range(1, m)] + [0]
        check_language(chain_rows, '1' * m + '0' + '1' * m)
        rise_rows = [sum(1 << j for j in range(i + 1, m)) for i in range(m)]
        check_language(rise_rows, '1' * m)
    print('Each family checked for parameters 1 through 5, all word lengths.')
    for n in range(1, 5):
        count = 0
        for rows in product(range(1 << n), repeat=n):
            w = shortest(rows)
            check_language(rows, w)
            count += 1
        print(f'{n} vertices: {count} matrices checked, all word lengths.')


if __name__ == '__main__':
    check()
