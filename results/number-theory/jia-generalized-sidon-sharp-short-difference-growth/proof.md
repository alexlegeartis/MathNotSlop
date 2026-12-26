# Sharp short-difference growth for generalized Sidon sets (1991)


## Source and exact scope
Guy (ed.), Western Number Theory Problems, December 19 and 22, 1991, p.14, Problem 91:12 (Xingde Jia), https://westcoastnumbertheory.org/wp-content/uploads/2018/02/wcnt-problems-1991.pdf#page=14. The exact question asks if an infinite B3 set of nonnegative integers (repeated summands permitted) must have O(x^(2/3)) distinct positive differences at most x. The last line asks a more general question with more summands, without a specific exponent. We give the following complete, sharp parity-dependent theorem. No extra original-question count.

## Definitions and theorem
B_h means all h-term unordered multisets of elements of A have distinct integer sums, allowing repetitions. For a nonempty B_h set, this holds for all lengths 1 through h by padding a common element. Let h>=2, r=floor(h/2), D=(A-A) intersect positive integers, F_A(x)=sup_R |D intersect [R,R+x]| and G_A(x)=|D intersect [1,x]|.

1. For every B_h A, F_A(x)=O_h((x+1)^(1/r)), with constant independent of A.
2. If h is odd and A is infinite, F_A(x)=o_A(x^(1/r)).
3. If h is even, there exists an infinite B_h A for which limsup G_A(x)/x^(1/r)>0.
4. If h is odd, for every positive function w(x)->infinity there exists one infinite B_h A with limsup w(x)G_A(x)/x^(1/r)=infinity, and limsup log G_A(x)/log x=1/r.

In particular h=3 gives zero upper Banach density of D, no universal sublinear rate, and the original O(x^(2/3)) is false.

## Upper bounds
For any interval of length x containing N points of A, their binomial(N+h-1,h) h-multiset sums are distinct integers in an interval of length hx. Therefore N<=C_h(x+1)^(1/h), uniformly over interval position. Since A is B2, each d in D determines a unique directed edge (u,v) with u>v, d=u-v. In any set of edges corresponding to d in a fixed interval I of length x, each vertex can be incident to at most 2 C_h(x+1)^(1/h) edges: the possible other endpoints are in two translated/reflected copies of I.

Let E be the number of such edges. If E is at most 8rC_h(x+1)^(1/h), the desired bound is immediate (for h odd, this is already negligible). Otherwise one can greedily choose r pairwise vertex-disjoint edges, with at least E/2 choices at every step: at most 2(r-1) endpoints have already been used, each forbidding at most 2C_h(x+1)^(1/h) edges. Thus there are at least (E/2)^r/r! unordered r-tuples of pairwise vertex-disjoint edges. Let S be their sums of r positive differences, all in rI (length rx). If two such tuples have the same sum, the equality of the 2r-term multisets obtained by transposing all lower endpoints forces the difference of the multisets of upper and lower endpoints to coincide. Since each tuple has all 2r endpoints distinct, their upper-endpoint sets coincide and their lower-endpoint sets coincide. For any one sum, there are at most r! matchings between these fixed two endpoint sets. Hence |S| >= (E/2)^r/(r!)^2. The interval contains at most rx+1 integers, proving assertion 1.

For h=2r+1 and any fixed m, choose distinct a_1,...,a_m in A. Remove from the edge set those incident to any of these points, costing at most 2mC_h(x+1)^(1/h). If original E<=max(8r,4m+16r) C_h (x+1)^(1/h), it is negligible at the x^(1/r) scale. Otherwise the reduced set has >=E/2 edges and the previous greedy argument yields |S| >= (E/4)^r/(r!)^2. Here each tuple used in S avoids all fixed points. The m translates S+a_i are pairwise disjoint: if s+a_i=s'+a_j for i!=j, the resulting equality of (2r+1)-term multisets contains a_i on one side and not the other, contradicting B_h. Their union is contained in an interval of length rx+(max a_i-min a_i), so m(E/4)^r/(r!)^2<=rx+(max a_i-min a_i)+1. Divide by x, take limsup uniformly over I, then send m to infinity. This proves assertion 2.

## A finite digit construction and separation lemma
Fix a prime p>h, base B=(2h+1)p, and put
b_t=sum_{j=1}^r [t^j mod p] B^(r-j),  t=0,...,p-1,
where residues are chosen in [0,p-1]. The p integers b_t are distinct (highest digit t), lie in [0,B^r), and form a B_r set. Indeed for sums of <=r terms no carries occur, equality gives all power sums up to degree r modulo p, and for common length l<=r, Newton identities (invertible indices 1,...,l in F_p) determine the elementary symmetric polynomials from the first l power sums. Therefore the monic product polynomials over F_p coincide and the multisets of t coincide.

Moreover, for p sufficiently large compared with T, any two unequal multisets of the same length l<=r-1 have sums of b_t at distance >hT. Write b_t=B H_t+L_t with L_t in [0,p-1]. If two such sums differ by <=hT, then the integer difference of their H-sums must be zero, since otherwise the absolute difference is at least B-l(p-1)>hT. No carries in the H-sums gives equality of the first r-1 power sums modulo p, and Newton identities again imply identical multisets, contradiction. For r=1 only l=0 occurs, vacuous.

## Finite B_h extension by pairs
Given finite nonempty B_h A0⊂[0,T], choose p>hT+h+2 prime as large as desired. Let B and b_t be as above.
If h is even, set M=1; if h is odd, choose an integer M>hT+1. Define
d_t=M((h+1)B^r+b_t),  X=M(h+2)B^r.
These are p distinct positive integers <X. Adjoin pairs (C_t,C_t+d_t), t=0,...,p-1, with positive integer centers chosen in order satisfying C_0>4h(X+T+1), C_{t+1}>4h(C_t+X+T+1). They are distinct from A0 and all other pairs.

Suppose two h-multiset sums coincide. If some center multiplicities differ, take largest t where they differ. Uncancelled center contribution has magnitude >=C_t; all smaller center contributions have total difference of magnitude <=h C_{t-1} (use C_{-1}=0); offsets and old terms total difference <=h(X+T). These contradict the growth bound, so all center multiplicities coincide.

Write s for total number of new summands per side, equal on both sides. Remaining equality is sum c_t d_t + old_difference=0, where sum |c_t|<=s<=h, and |old_difference|<=hT. The baseline (h+1)B^r in d_t forces sum c_t=0: otherwise offset magnitude at least M((h+1)B^r-hB^r)=M B^r>hT. Thus total positive and negative multiplicities are the same l<=floor(s/2)<=r.

If h even and s=h, old difference vanishes and B_r uniqueness gives all c_t=0. If h even and s<h, l<=r-1 and the digit separation lemma excludes any unequal l-multisets with offsets within hT, again all c_t=0. If h odd, M>hT implies old difference must vanish, and B_r uniqueness gives all c_t=0. In every case the counts of upper endpoints coincide, hence counts of lower endpoints as well. The remaining old sums have the same length and their multisets match by A0 being B_h. Therefore the extension is B_h and realizes at least p distinct differences below X.

## Infinite sequence and sharpness
Start with {0} and repeatedly apply the finite extension, with p arbitrarily large each stage, so the scales X increase. Every pair of h-multisets in the union occurs in one finite B_h extension and the union is B_h.
For h even, M=1 at every stage; X=(h+2)(2h+1)^r p^r, and G_A(X)>=p, so the limsup in assertion 3 is at least [(h+2)(2h+1)^r]^(-1/r)>0.
For h odd, first choose M>hT+1 then choose p arbitrarily large. For stage j take p such that p^r>=M^j, X strictly increasing and w(X)>=j M^(1/r). Then G_A(X)>=p = c_h X^(1/r)/M^(1/r), with c_h=[(h+2)(2h+1)^r]^(-1/r). This yields w(X)G_A(X)/X^(1/r)>=c_h j. The choice p^r>=M^j gives log M/log X<=1/(j+1), so limsup log G_A(X)/log X>=1/r; the upper bound gives equality. All assertions follow.

## Related work and scope
The use of B_h sum and difference counting and finite-field power sums is classical. Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan, *Induced Subgraphs of Induced Subgraphs of Large Chromatic Number*, Combinatorica 44 (2024), 37–62, [DOI](https://doi.org/10.1007/s00493-023-00061-4), §4.1 Claim 1, use the related triangle property of B3 differences. Our proof uses disjoint-edge multiset matching and a finite extension construction. Searches of the contemporary literature and public problem archives did not locate an earlier matching full theorem; this is not a guarantee of absolute priority. The result gives one historical answer and its natural extension, not separate original-question counts.

AI Usage: Research led by OpenAI Dot; independent OpenAI Dot mathematical and source audit passed. No human peer review or Lean formalization claimed.
