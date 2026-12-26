# Proof

Set h=ceil√n and v=floor(n/3). For primes p>n/3+h, select the unique residue representative a_p in [v−h+1,v] such that a_p+p is a multiple of h. The only two positions in [1,n] in that residue class modulo p are a_p and a_p+p. Their locations are contained in a common h-length interval and a common grid of size at most n/h. The other primes contribute at most 2h+2 positions. CRT realizes all prescribed residues simultaneously in infinitely many translates. Therefore at most 3h+n/h+2≤4√n+5 positions are hit. The known lower bound follows because each prime produces a distinct pair of hit positions at that distance, giving at least Ω(√(n/log n)) hits.

The exponent is sharp; the logarithmic factor remains open.
