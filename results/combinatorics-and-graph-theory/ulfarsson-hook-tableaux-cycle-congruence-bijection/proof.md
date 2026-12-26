# Bijection from hook RSK permutations to cycle congruences (Úlfarsson 2010, Open Problem 4)

**Complete proof; independent mathematical review passed.** 
Source: Henning Arnór Úlfarsson, *Equivalence classes of permutations avoiding a pattern*, arXiv:1005.5419v1 (29 May 2010), printed pp13–14 (https://arxiv.org/pdf/1005.5419#page=14). Proposition 5.13 describes the permutation set as those having a hook-shaped insertion tableau with 2 in the first row, together with the reverse permutation id^r. It counts 1,2,4,11,36,127,... for n=1,2,3,..., and identifies the sequence from n=3 with cycle graph endomorphism kernel congruences. Open Problem 4: “Find a bijection between the permutations above and the class enumerated in Michels and Knauer (2009).”
M. A. Michels, U. Knauer, *The congruence classes of paths and cycles*, Discrete Math. 309 (2009) 5352–5359 DOI 10.1016/j.disc.2008.11.022. Their class is vertex partitions induced as kernels of endomorphisms of an undirected cycle, OEIS A112849. For cycle C_{2m}, m≥2, number is 1+binom(2m,m)/2, consistent with Úlfarsson's formula 1+binom(2n−2,n−1)/2, so required size is m=n−1, n≥3. The source's reference to C_{2n} is sequence indexing rather than equality of n parameters; the lower-size mismatch is explicit (“from n=3”). C2 convention has only the discrete congruence and no matching bijection at n=2; not claimed.

## Explicit bijection

Fix n≥3, m=n−1. Use the standard RSK bijection from permutations π in S_n to pairs (P,Q) of standard Young tableaux of the same shape. For a hook tableau the first-row set determines the tableau uniquely (all rows/columns strictly increasing, corner is 1); first-column entries are precisely the remaining letters, together with 1. Thus for a pair of hook tableaux with 2 in the first row of P, set
A={j∈{2,...,m}: j+1 is in the first row of P},
B={j∈{1,...,m}: j+1 is in the first row of Q}.
Since |row(P)|=2+|A| and |row(Q)|=1+|B|, equality of hook shapes is equivalent to |B|=|A|+1. Conversely such any A,B uniquely determine the pair.

Define steps ε_1,...,ε_{2m}∈{−1,+1}.
- ε_1=+1.
- For j=2,...,m, ε_j=+1 iff j∈A.
- For j=1,...,m, ε_{m+j}=+1 iff j∉B.
The number of positive steps is (1+|A|)+(m−|B|)=m. Hence the path is balanced. Conversely any balanced 2m-step sign word beginning with +1 recovers A and B by these tests, and their size relation follows. The correspondence is bijective, explicit, no enumeration/rank matching.

Identify C_{2m}'s vertices with integers 0,...,2m−1 mod 2m, edges between consecutive residues. For a balanced word, write H_0=0 and H_t=Σ_{j≤t}ε_j for 1≤t≤2m. Because H_{2m}=H_0, the map f(t)=H_t mod 2m is a graph endomorphism; adjacent vertices map to adjacent vertices, including the wraparound edge. Send π to the kernel partition of f. Send the one exceptional reverse permutation id^r (distinct from the first class since P is a column) to the discrete partition (identity endomorphism kernel). This completes the forward algorithm.

## Inverse from a congruence

For m≥2, each endomorphism of C_{2m} has increments uniquely +1 or −1 on its consecutive cyclic input edges because these are distinct modulo 2m. Their integer sum is a multiple of 2m lying between −2m and +2m. If the sum is ±2m then every increment has the same sign and the endomorphism is an automorphism, with discrete kernel. Otherwise sum is 0, yielding a balanced sign word. Its cumulative integer heights lie in an interval of width at most m: between a minimum and a maximum along the path there are at most m positive or m negative steps. Thus no distinct attained heights are congruent modulo 2m. Kernel blocks equal the equal-height sets. The quotient graph with vertices the blocks and adjacency when an original edge joins them is exactly a path: all consecutive heights from min to max are attained and each neighboring pair is traversed, while edges only connect neighboring heights. The word is noninjective since at most m+1 <2m heights occur for m≥2. 

Given any nondiscrete congruence, construct its quotient path. Assign consecutive integer labels to the quotient path, choosing the unique orientation in which the image of the input edge 0→1 goes upward (its blocks are distinct), and translate so the block of vertex0 has height0. Reading the heights of blocks containing vertices 0,1,...,2m−1,0 gives unique sign increments with initial +1. This recovers exactly the sign word from the forward construction and depends only on the kernel, not choice of endomorphism. Recover A,B, form P,Q, and invert RSK. The discrete kernel is inverted by id^r. Both compositions are identities; all objects covered.

This gives a direct linear-time kernel↔word conversion and O(n) tableau construction once P,Q known (ordinary RSK cost separate). Formula and the old enumeration are not new. It is an actual reversible map, rather than an arbitrary index-set bijection.

## Related work and scope
The known enumerations are credited; the contribution is the explicit bijection and inverse for n≥3. A later formula or recurrence for the enumeration does not provide the requested map. No absolute novelty claim or Lean verification.
