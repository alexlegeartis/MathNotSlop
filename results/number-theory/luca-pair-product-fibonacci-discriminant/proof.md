# Proof

[Original Conjecture 1.2 (2021), p. 299](https://www.fq.math.ca/Papers/59-4/luca10142020.pdf#page=2). The even branch as printed has an apparent factor-two error already contradicting Table 1. We prove the corrected full all-k formula, including the conjectured odd branch. We credit the author's established overlap product and the exact determination of the discriminant of f_k; no irreducibility claim.

## Theorem
For k≥3, let a_h=v2(Disc(h_k)). Then
a_h = k(k−2)(k−3)/4 (even k), and (k−1)(k²−5)/4 (odd k).
This proves the odd conjecture and the even correction matching every table entry. Together with Luca's known sign and odd factor it gives the exact discriminant of h_k.
 
## Deformation proof
For m≥4 let F_t(X)=X^m−tX^{m−1}+1. Label all m roots β_1,...,β_m, with multiplicity. For an unordered pair of two-element subsets A={i,j}, B={r,s} of the labeled roots with A∩B=∅, define P_A=β_iβ_j, P_B=β_rβ_s. Let
D(t)=∏_{ {A,B}, A∩B=∅} (P_A−P_B)^2.
The outer product is unordered, with each pair counted once. It is symmetric in the roots and thus D(t)∈Z[t] by the fundamental theorem of symmetric polynomials. 
 
**No disjoint collision if t≠0, over every characteristic.** All roots are nonzero. A root β satisfies β−t=−β^{−(m−1)}. For a pair of roots a,b, multiplying yields P−t S+t²=P^{−(m−1)}, where S=a+b, P=ab. Hence equal products from two pairs give equal sums if t≠0. The associated monic quadratics X²−SX+P coincide, so the two pairs have the same unordered multiset of root *values*. But F_t has at most one double root and all others simple. Indeed F_t'(X)=X^{m−2}(mX−(m−1)t). If characteristic divides m or m−1, this derivative does not vanish at any nonzero root, since m and m−1 are coprime and t≠0. Otherwise the linear factor has a simple zero, and this case excludes characteristic 2. A repeated root therefore has multiplicity exactly two (multiplicity ≥3 would force derivative to vanish to order at least 2, including positive characteristic). Two disjoint index pairs with the same multiset would require two different double roots or a single root of multiplicity ≥4. Both are impossible. This proves noncollision, including specializations with one double root.
 
In characteristic zero, D(t) can have no zero outside t=0, so it is C t^d with C a nonzero integer. For every prime p, evaluate at t=1 over an algebraic closure of F_p. Noncollision shows D(1)≠0 there, hence p∤C. This uses the same polynomial expression under specialization, including multiplicities. Therefore C=±1. It is enough to count zero order d at t=0.
 
At t=0, roots are distinct and of the form β_j(0)=η ζ^j, j∈Z/mZ, η^m=−1 and ζ primitive mth root of unity. Each labeled root is locally analytic in t, and implicit differentiation gives β_j'(0)=1/m because F_0'(β)=mβ^{m−1} and ∂_t F_t(β)=−β^{m−1}. Products at t=0 coincide precisely when indices have the same sum modulo m. For two distinct pairs with same sum, they cannot share an index. Also their root sums differ: equality of both sum and product would yield identical root multisets, impossible with distinct roots and disjoint labels. The derivative of their product difference at t=0 is the difference of the root sums divided by m, thus nonzero. Each colliding pair contributes exactly two to d, and each other factor contributes zero.
 
If m odd, for each sum class s there are (m−1)/2 unordered distinct pairs of indices with sum s: there are m ordered choices and one equal pair to remove. Hence
d=2m binom((m−1)/2,2)=m(m−1)(m−3)/4.
If m even, even s admit two equal pairs, odd s none; each parity has m/2 classes. Hence
d=m[binom((m−2)/2,2)+binom(m/2,2)] = m(m−2)^2/4.
 
## Delete the distinguished root by a one-variable parameter
We need the disjoint product only on roots other than the distinguished root 1 of F_2=(X−1)f_{m−1}. To calculate excluded factors, work over Laurent ring Z[u,u^{-1}], and choose t(u)=u+u^{−(m−1)}. Then u is a root of F_{t(u)}. The quotient F_{t(u)}(X)/(X−u) is monic with coefficients in this Laurent ring (division by a monic linear factor). Let R(u) be the product of squared differences for the unordered disjoint index-pair comparisons which contain the chosen label u. Explicitly
R(u)=∏_{i<j,ℓ∉{i,j}} (α_iα_j−uα_ℓ)^2
where α's are the m−1 remaining labeled roots. This is symmetric in the α's and R(u)∈Z[u,u^{-1}].
By noncollision, R(u) cannot vanish at nonzero complex u unless t(u)=0, equivalently u^m=−1. At each such point u_0, the root u_0 is distinguished (index 0 by choosing η=u_0 above). The parameter derivative t'(u_0)=1−(m−1)u_0^{−m}=m≠0. Therefore the local analytic labeled roots as functions of t give exactly the same simple product-difference collisions as above, and each squared factor contributes order two. The distinguished-label collision number is independent of u_0 (choose η=u_0). Denote its doubled number by e. Hence, after multiplying by a power of u to remove negative exponents, factorization of a polynomial over C yields
R(u)=C' u^v (u^m+1)^e
for integer v (possibly negative) and nonzero integer C' (leading Laurent coefficient). For any prime p choose u in algebraic closure of F_p with u≠0 and u^m+1≠0; such a u exists because this field is infinite. Then t(u)≠0 and noncollision implies R(u)≠0 over that field, so p∤C'. Thus C'=±1.
 
For fixed ℓ≠0 (the index paired with 0), colliding other pairs share sum ℓ, and automatically exclude 0 and ℓ. If m odd there are (m−1)/2 pairs with sum ℓ, of which one is {0,ℓ}. So
e=2(m−1)(m−3)/2=(m−1)(m−3).
If m even and ℓ odd there are m/2 pairs, if ℓ even nonzero there are (m−2)/2 pairs, each minus the pair {0,ℓ}. Thus
e=2[(m/2)(m−2)/2+((m−2)/2)(m−4)/2]=(m−2)^2.
The counting is independent of orientation of comparison, because each excluded comparison contains exactly one occurrence of the designated label and has a unique other index ℓ.
 
At u=1, t=2 and F_2=(X−1)f_{m−1}. Here f_{m−1}(1)=2−m≠0 for m≥4. Hence the disjoint-pair product on roots of f_k alone is D(2)/R(1), with valuation d−e. We get (m−4)(m−1)(m−3)/4 for m odd, and (m−4)(m−2)^2/4 for m even. Both nonnegative integers. (m=4 gives zero, correctly no disjoint pair comparisons among 3 roots.)
 
## Full discriminant
Every unordered comparison between two distinct pair-product roots of h_k either involves disjoint labels, just handled, or shares exactly one label r. The latter factors are (α_r α_i−α_r α_j)^2=α_r²(α_i−α_j)^2. For every i<j, there are k−2 possible shared r. For each fixed r the product of α_r² occurs binom(k−1,2) times. Since ∏ α_r=±1 by constant coefficient, the entire overlap product is Disc(f_k)^{k−2}. This is Luca's §2 overlap identity, credited, and he proves v2(Disc(f_k))=0 for even k, k−1 for odd k (Theorem 1.1(iii), Lemma 2.1). Consequently
a_h=(d−e)+(k−2)v2(Disc(f_k)).
If k even then m odd, d−e=(k−3)k(k−2)/4. If k odd then m even, d−e=(k−3)(k−1)^2/4 and adding (k−2)(k−1) gives (k−1)(k²−5)/4. QED.
 
The deformation in fact proves the disjoint-pair product exactly up to sign, not just its valuation; this is a companion, not separate count.
