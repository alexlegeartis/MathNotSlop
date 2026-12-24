# Exact arithmetic check of the two residue tables.
T = [(0,1,1), (0,2,0), (0,2,1), (1,0,0),
     (1,0,1), (1,1,0), (1,2,0), (1,2,1)]

def vertices(cell):
    i,j,d = cell
    return ([(i,j),(i+1,j),(i,j+1)] if not d
            else [(i+1,j),(i,j+1),(i+1,j+1)])

def transform(cell, g):
    p = [g(i,j) for i,j in vertices(cell)]
    i,j = min(x for x,y in p), min(y for x,y in p)
    d = int((i,j) not in p)
    assert set(p) == set(vertices((i,j,d)))
    return i,j,d

def reduce(cell, a,b,d):
    i,j,o = cell
    q = j//d
    return (i-q*b)%a, j-q*d, o

def table(base, a,b,d):
    result = {}
    for k, tile in enumerate(base):
        for c in tile:
            residue = reduce(c,a,b,d)
            assert residue not in result
            result[residue] = chr(65+k)
    assert len(result) == 2*a*d
    return [' '.join(result[i,j,0]+result[i,j,1] for i in range(a))
            for j in range(d)]

R = lambda i,j: (-i-j,i)
S = lambda i,j: (i+j,-j)
RT = [transform(c,R) for c in T]
RRT = [transform(c,R) for c in RT]
assert table([T,RT,RRT],6,2,2) == [
    'CC AA CB BB AA AA', 'CA AB BC BB BC CC']
Tp = [(i,j+1,o) for i,j,o in T]
STp = [transform(c,S) for c in Tp]
assert table([Tp,STp],2,1,4) == [
    'BB BB', 'BB AA', 'BA AB', 'AA AA']
print('Verified all 24 and 16 triangular residues.')
