# Positive measure of the set of S-exponential densities (2015)

Shevelev conjectured that the set of densities of exponentially S-numbers is null. We prove that it has positive Lebesgue measure and give a convergent expectation for its exact measure. The proof isolates the prime 2 in the Euler product and controls all remaining prime factors uniformly.

Write $u_i=1_{\{i\in S\}}$ for $i\ge2$. The known Euler product for the density  is $$h(u)=\prod_p L_p(u),\qquad L_p(u)=1-p^{-2}+(1-p^{-1})\sum_{i\ge2}u_i p^{-i}.$$ Convergence is uniform on the binary sequence space since each factor is in $[1-p^{-2},1]$. Its compact image is $K$. Let $x(u)=\sum_{i\ge2}u_i2^{1-i}$ and $B(u)=\prod_{p\ge3}L_p(u)$. Then $$h(u)=\tfrac14(3+x(u))B(u),\qquad 8/\pi^2\le B(u)\le1.$$ For lexicographically ordered distinct sequences $u<v$, if the first differing index is $j$, the difference in the sum at each prime is at least $p^{-j}(1-1/(p-1))$. It is nonnegative for $p=2$, strictly positive for $p\ge3$. Thus $h(v)>h(u)$ and $B(v)>B(u)$, even for the two representations of a dyadic number.

<div class="theorem">

For independent fair Bernoulli variables $U_i$, $i\ge2$, $$\operatorname{Leb}(K)=\frac14\mathbb E\left[\prod_{p\ge3}
 \left(1-p^{-2}+(1-p^{-1})\sum_{i\ge2}U_i p^{-i}\right)\right].$$ In particular $2/\pi^2<\operatorname{Leb}(K)<1/4$.

</div>

<div class="proof">

*Proof.* First, monotonicity gives $h(v)-h(u)\ge(2/\pi^2)(x(v)-x(u))$ for $u<v$. The map $h(u)\mapsto x(u)$ is a Lipschitz surjection onto $[0,1]$, so measure is already at least $2/\pi^2$.

For the exact value, for each prefix $w$ of $m$ bits form the interval $$I_w=[h(w0^\infty),h(w1^\infty)].$$ These intervals are disjoint at each level, by strict lexicographic monotonicity. Their unions $K_m$ are nested, contain $K$, and have intersection $K$: a point in every union determines coherent prefixes, and the interval diameters tend uniformly to zero. The latter follows from uniform Euler product convergence and binary tail bounds. Put $u=w0^\infty$, $v=w1^\infty$. Then $x(v)-x(u)=2^{-m}$. For each $p\ge3$, $L_p(v)-L_p(u)=p^{-(m+2)}$, so telescoping products of numbers in $[0,1]$ gives $$0\le B(v)-B(u)\le\sum_{p\ge3}p^{-(m+2)}=O(3^{-m}).$$ It follows uniformly that $$|I_w|=2^{-m} B(u)/4 +O(3^{-m}).$$ Summing, $\operatorname{Leb}(K_m)=2^{-m}\sum_w B(w0^\infty)/4+O((2/3)^m)$. Uniform convergence of the tails of $B$ implies that these finite averages tend to $\mathbb E B(U)$. Continuity of finite measure from above proves the formula. Almost surely the bit sequence is neither all-zero nor all-one; strict monotonicity gives $8/\pi^2<B(U)<1$, proving both strict inequalities. ◻

</div>

The total length of the complementary gaps inside $[6/\pi^2,1]$ is therefore $1-6/\pi^2-\operatorname{Leb}(K)$, strictly less than the interval length. The same bits are used at every prime in the expectation: it is not a product of the individual expectations. The prefix error is geometric; truncating primes at $P>1$ introduces at most $\sum_{p>P}p^{-2}\le1/(P-1)$ error in the product.

# Related work and scope

Shevelev  established density existence, monotonicity, perfectness and the gap structure. Only the measure-zero conjecture is refuted here. The proof uses the classical product for $\zeta(2)$, not a new theorem about individual density values. No matching positive-measure result was found in the current literature and catalogue screen.

## AI Usage

OpenAI Dot isolated the binary prime-two factor, derived the Lipschitz bound and exact cylinder-measure calculation, and prepared the proof.

## AI Reviewers

Independent OpenAI Dot review checked the original conjecture, the Euler factors, lexicographic order, nested cylinders, and expectation convergence.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
