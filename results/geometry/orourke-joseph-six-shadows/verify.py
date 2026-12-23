from itertools import combinations, product
glyphs = [
    "#####/....#/....#/#...#/#####",
    "#####/#...#/#...#/#...#/#####",
    "#####/#..../#####/....#/#####",
    "#####/#..../####./#..../#####",
    "#####/#...#/#####/#..../#....",
    "#...#/#...#/#####/#...#/#...#",
]
pairs = list(combinations(range(4), 2))
mask = [{(a,b) for b,r in enumerate(g.split("/"))
               for a,c in enumerate(r) if c=="#"} for g in glyphs]
allowed = {x for x in product(range(5), repeat=4)
             if all((x[i],x[j]) in A for (i,j),A in zip(pairs,mask))}
seen = {(0,0,0,0)}
assert seen <= allowed
todo = list(seen)
while todo:
    x = todo.pop()
    for i in range(4):
        for delta in (-1,1):
            y = x[:i] + (x[i]+delta,) + x[i+1:]
            if y in allowed and y not in seen:
                seen.add(y)
                todo.append(y)
assert len(seen)==81 and allowed-seen=={(0,3,2,2)}
assert [{(x[i],x[j]) for x in seen} for i,j in pairs]==mask
print([len(A) for A in mask])
