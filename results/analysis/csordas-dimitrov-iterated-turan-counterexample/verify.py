from math import prod
p = [1]
for r in (1, 1, 22, 22, 22):
    b = [0]*(len(p)+1)
    for j,v in enumerate(p):
        b[j] += r*v
        b[j+1] += v
    p = b
assert p == [10648,22748,13618,1585,68,1]
a = [sum(p[j]*prod(range(k-j+1,k+1)) for j in range(min(k,5)+1)) for k in range(11)]
assert a == [10648,33396,83380,170110,304728,500128,771076,1134330,1608760,2215468,2977908]
for _ in range(4):
    a = [a[i]**2-a[i-1]*a[i+1] for i in range(1,len(a)-1)]
assert a[0] > 21687*10**68
assert 0 < a[1] < 34767*10**69
assert a[2] > 55941*10**70
assert 34767**2 < 21687*55941
t = a[1]**2-a[0]*a[2]
assert t < 0
print("T5(5) =",t)
