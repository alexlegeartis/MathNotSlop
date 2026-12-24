from itertools import combinations, product
from math import prod

def beta(n, ranks):
    table = [[0]*(n+1) for _ in range(n+1)]
    table[0][0] = 1
    for a in range(1,n+1):
        for b in range(1,a+1):
            table[a][b] = table[a-1][b-1]+b*table[a-1][b]
    result = 0
    for k in range(len(ranks)+1):
        for subset in combinations(ranks,k):
            counts = [n]+[n-r for r in subset]+[1]
            result += (-1)**(len(ranks)-k)*prod(table[a][b] for a,b in zip(counts,counts[1:]))
    return result

def beta_word(word):
    g = [1]
    for letter in reversed(word):
        weights = [(k+1)*v for k,v in enumerate(g)]
        total = sum(weights)
        g = [sum(weights[:j-1]) if letter == 'b' else total-sum(weights[:j-1])
             for j in range(1,len(g)+2)]
    return sum((k+1)*v for k,v in enumerate(g))

x=beta(14,[1,3,5,7,9,11,12])
y=beta(14,[2,4,6,8,10,12])
assert (x,y)==(236953449224310,238040324121600)
assert beta_word('babababababb')==x and beta_word('abababababab')==y
print(x,y,y-x)
for n in range(3,15):
    prediction=''.join('b' if i%2==0 else 'a' for i in range(n-3))+'b'
    values={''.join(w):beta_word(w) for w in product('ab',repeat=n-2)}
    best=max(values.values())
    if n<14: assert values[prediction]==best
    else: assert [w for w,v in values.items() if v==best]==['abababababab']
    print(n,best)
