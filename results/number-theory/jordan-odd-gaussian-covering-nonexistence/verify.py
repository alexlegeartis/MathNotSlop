N = 10**6
C = 10**18
composite = bytearray(N+1)
for p in range(2, 1+int(N**0.5)):
    if not composite[p]:
        composite[p*p:N+1:p] = bytes([1])*((N-p*p)//p+1)
norms = []
for p in range(3,N+1):
    if not composite[p]:
        if p%4 == 1: norms.extend([p,p])
        elif p*p <= N: norms.append(p*p)
norms.sort()
assert len(norms)==78437 and norms[99]==557
def ceildiv(a,b):
    assert a>=0 and b>0
    return (a+b-1)//b
M=P=C
S=0
dist=[0]*201
dist[1]=C
for i,q in enumerate(norms):
    r=q-1
    if i<100:
        assert r<800
        v=4*M-C*r
        for w in range(1,201):
            if 4*w<r: v+=(r-4*w)*dist[w]
        # v may be assembled with an exact negative summand but final is nonnegative.
        S+=ceildiv(v,3*r)
        nd=[0]*201
        for w in range(1,201):
            if dist[w]:
                nd[w]+=ceildiv(dist[w]*(3*q-4),3*q)
                pp=q*q
                for a in range(1,200//w):
                    nd[w*(a+1)]+=ceildiv(dist[w]*4*r,3*pp)
                    pp*=q
        dist=nd
        if i==99: assert S==604244942614519193
    else:
        S+=ceildiv(4*P,3*r*r)
    M=ceildiv(M*(3*r+4),3*r)
    P=ceildiv(P*(3*r*r+4*(3*q-1)),3*r*r)
assert S==770885299423855478
assert P==6038001134855871506764
assert S<78*C//100 and P<6100*C
print(S,P)
