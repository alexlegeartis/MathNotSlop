"""Exact lower certificate for the bipartite priority elimination count."""
S = 10**6
prev = [0]
checks = [
    0, 2000000, 6000000, 15000000, 34833332, 77777774,
    169536712, 363637094, 771054444, 1621020850, 3385571112,
    7034159740, 14553336674, 30005879386, 61686608874,
    126505451182, 258889677328, 528848209626, 1078596985228,
    2196760795086, 4468600519800
]
for m in range(1, 21):
    cur = [0]*(1 << m)
    for w in range(1 << m):
        a = b = total = 0
        for j in range(m):
            bit = (w >> j) & 1
            weight = a if bit else b
            if weight:
                deleted = (w & ((1 << j)-1)) | ((w >> (j+1)) << j)
                total += weight*prev[deleted]
            if bit:
                b += 1
            else:
                a += 1
        cur[w] = total//(a*b) if a*b else m*S
    assert sum(cur) == checks[m], m
    prev = cur
Q = sum(prev)
D = (1 << 20)*S
assert Q > 4*D
assert 100*Q > 426*D
print(f"Exact lower bound: {Q}/{D}; PASS")
