#!/usr/bin/env python3
"""Exact finite verification for the sharp five-smooth spread theorem."""

def smooth(bound):
    result = []
    a = 1
    while a <= bound:
        b = a
        while b <= bound:
            c = b
            while c <= bound:
                result.append(c)
                c *= 5
            b *= 3
        a *= 2
    return sorted(result)


def sums(coins):
    bits = 1  # bit zero is the empty subset
    for coin in coins:
        bits |= bits << coin
    return bits


def strict_prefix(bound):
    coins = smooth(bound)
    represented = 0
    for i, least in enumerate(coins):
        rest = (w for w in coins[i+1:] if 9*w < 16*least)
        represented |= sums(rest) << least
    absent = [n for n in range(1, bound+1) if not ((represented >> n) & 1)]
    return len(coins), absent


def band(k, coins):
    x = 1 << k
    return [w for w in coins if x <= w and 9*w < 16*x]


def main():
    number_of_coins, misses = strict_prefix(6238)
    assert number_of_coins == 153 and misses == [137]
    witness = [27, 30, 32, 48]
    assert witness == sorted(set(witness))
    assert set(witness) <= set(smooth(137))
    assert sum(witness) == 137 and 9*witness[-1] == 16*witness[0]

    coins = smooth((16*(1 << 17)-1)//9)
    seed = band(10, coins)
    assert seed == [
        1024, 1080, 1125, 1152, 1200, 1215, 1250, 1280, 1296,
        1350, 1440, 1458, 1500, 1536, 1600, 1620, 1728, 1800,
    ]
    lo, hi = 6239, 18415
    mask = (1 << (hi-lo+1))-1
    assert (sums(seed) >> lo) & mask == mask
    assert 9*(hi-2*lo) >= 32*(1 << 10)

    odd_counts = [sum(w % 2 for w in band(k, coins)) for k in range(11, 18)]
    assert odd_counts == [3, 3, 3, 4, 4, 4, 4]
    assert 9*5**6 <= (1 << 18) and 5*9 < 3*16
    print("strict missed integers through 6238:", misses)
    print(f"seed: {len(seed)} coins; all {hi-lo+1} sums from {lo} through {hi}")
    print("odd weights in bands 11--17:", odd_counts)
    print("all exact checks passed")


if __name__ == "__main__":
    main()
