from math import factorial
from pathlib import Path

def powers(z):
    for p in range(2, z.bit_length()):
        lo, hi = 1, 1 << ((z.bit_length() + p - 1)//p)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**p <= z:
                lo = mid
            else:
                hi = mid
        if lo > 1 and lo**p == z:
            yield lo,p

close = [tuple(map(int,s.split())) for s in Path('finite.tsv').read_text().splitlines()]
assert close == [(6,5,4),(7,5,4),(10,9,6),(11,9,6)] + [(n,12,10) for n in range(14,20)] + [(24,17,14),(22,20,16)]
large = [(n,m,l) for m,l,stop in [(3,2,37),(5,4,37),(9,6,202),(12,10,38)]
         for n in range(max(m+1,2*l),stop)]
sol = sorted((n,m,l,x,p) for n,m,l in close + large for x,p in
             powers(factorial(n)+factorial(m)+factorial(l)))
assert sol == [(4,3,2,2,5),(5,3,2,2,7),(7,5,4,72,2)]
assert Path('replay.log').read_text().splitlines()[-1] == 'done 0 0'
print(sol)
