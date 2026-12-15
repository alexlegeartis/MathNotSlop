# Effective bounds for small arithmetic derivatives

## Abstract

For every rational $\eta>1/2$, we give an explicit threshold beyond which every triple in Pasten's Small Derivatives Conjecture admits a nondegenerate arithmetic derivative of prime-coordinate norm less than $c^\eta$. The arithmetic input is the explicit rational abc inequality in OpenAI's preprint [O, Theorem A]. Given only the eventual bound $c\le\operatorname{rad}(abc)^M$ with $1<M<2$, the argument gives every $\eta>3/2-1/M$, improving Pasten's range $\eta>1-(2-M)/(4M)$. The improvement comes from controlling which two prime coordinates are deleted in the degenerate lattice. A family with exact minimum $(p+1)/2$ at height $p^2+1$ proves that the limiting exponent $1/2$ would be sharp under a specific case of Schinzel's Hypothesis H. Separately, Green and Sawhney’s theorem on Gaussian primes excludes every exponent below $1/4$ with no additional conjectural input.

## 1. Statements

Let $a,b,c$ be coprime positive integers with $a+b=c$ and $c>2$. They are then pairwise coprime. An arithmetic derivative supported on $abc$ is described by integers $u_p$ for primes $p\mid abc$, with $u_p=0$ at other primes. Its value at a positive integer $n$ is
$$
 D_u(n)=n\sum_{p\mid n}(v_p(n)/p)u_p .
$$
It satisfies the Leibniz rule. It is **additive on the triple** if $D_u(a)+D_u(b)=D_u(c)$ and **nondegenerate on the triple** if moreover $aD_u(b)-bD_u(a)\ne0$. Let $\lambda(a,b,c)$ be the minimum of $\|u\|_\infty$ over such vectors. We keep the exception of [P, Conjecture 3.9]: the three entries may not be $1,N,q$ in some order with $q$ prime. This exception only affects the uniform exponent, not the pointwise estimate below.

**Theorem 1.** If $1<M<2$ and $c\le\operatorname{rad}(abc)^M$ for all sufficiently large coprime triples, then on Pasten's allowed triples, for every $\eta>3/2-1/M$,
$$
 \lambda(a,b,c)<c^\eta
$$
for all sufficiently large $c$. If the cutoff in the input is computable, so is the output cutoff. In particular, using [O, Theorem A], this holds for every $\eta>1/2$. Explicitly, for rational $\eta\in(1/2,1)$ put $t=\eta-1/2$, $N=1+\lceil2/t\rceil$, and
$$
 C_\eta=\max\{\operatorname{tow}_6(10^{15}N),\;2^{1+\lceil512/t^2\rceil}\},
 \qquad
 \operatorname{tow}_0(x)=x,\quad
 \operatorname{tow}_{j+1}(x)=2^{\operatorname{tow}_j(x)} .
$$
Then $c>C_\eta$ suffices. This bound is not proposed as a feasible enumeration range.

**Theorem 2.** For every odd prime $p$ for which $q=(p^2+1)/2$ is prime,
$$
 \lambda(1,p^2,p^2+1)=(p+1)/2.
$$
If there are infinitely many such $p$, no exponent $\eta<1/2$ gives an eventual bound in Pasten's conjecture. Schinzel's Hypothesis H implies this infinitude. We make no claim that the bound with exponent exactly $1/2$ and coefficient one holds or fails on all allowed triples.

## 2. An unconditional pointwise estimate

Write $e_p=v_p(abc)$, $R=\operatorname{rad}(abc)$ and $E=\prod_{p\mid abc}\gcd(p,e_p)$. Let $A$ be the integer coefficient row for additivity: the entry at $p$ is $e_p a/p$ if $p\mid a$, $e_p b/p$ if $p\mid b$, and $-e_p c/p$ if $p\mid c$. Put $J=\|A\|_2/\gcd_p(|A_p|)$ and $s_p=p/\gcd(p,e_p)$. Say that two primes are in different entries if they divide different elements of $(a,b,c)$. At least two of the entries exceed one, so such pairs exist.

**Lemma 3.** One has
$$
 \lambda(a,b,c)\le \max\left\{\sqrt{J},\;\frac{J}{R/E}\min_{\substack{p,q\\\text{in different entries}}}s_ps_q\right\}.
 \tag{1}
$$

*Proof.* Let $m=\omega(abc)$. Additive vectors lie in the lattice $\Lambda=\mathbb Z^m\cap A^\perp$. Its Euclidean covolume in $A^\perp$ is $J$: after dividing $A$ by its coefficient gcd, extend a basis of $\Lambda$ by an integer vector on which this primitive row takes value one. The resulting basis of $\mathbb Z^m$ has volume one, with the last vector at distance $1/J$ from $A^\perp$. Minkowski's second theorem for $\Lambda$ and the cube section $A^\perp\cap[-1,1]^m$, whose $(m-1)$-volume is at least $2^{m-1}$ by Vaaler [V], gives linearly independent $u_1,\ldots,u_{m-1}$ in $\Lambda$ satisfying
$$
 1\le\|u_1\|_\infty\le\cdots\le\|u_{m-1}\|_\infty,\qquad
 \prod_{i=1}^{m-1}\|u_i\|_\infty\le J .
 \tag{2}
$$
This is the covolume version of the product bound used in [P, Theorem 2.6].

Define $L_n(u)=D_u(n)/n$. On the additive lattice degeneracy is precisely $L_a=L_b=L_c$, since equality of the first two and $a+b=c$ force equality with the third. The two rows defining this subspace can be taken to be $L_a-L_c$ and $L_b-L_c$. Within a given entry all columns are nonzero multiples of $(1,0)$, $(0,1)$ or $(-1,-1)$, respectively. Thus two columns from different entries are independent, and deletion of any such columns gives a coordinate projection that is an isomorphism from the degenerate rational subspace to $\mathbb Q^{m-2}$: the two omitted coordinates are recovered by solving a nonsingular two-by-two system. This uses equality of the three normalized derivative values, not their vanishing.

At least one $u_i$ in (2) is nondegenerate. If the first such vector is not the last, its squared norm is at most the product in (2). Otherwise the first $m-2$ vectors span the degenerate space. For each degenerate integer vector $u$ and prime $p\mid abc$, compare the normalized value on the entry divisible by $p$ to that on another entry, multiply by $R$, and reduce modulo $p$. The only term surviving is $(R/p)e_p u_p$, so $s_p\mid u_p$. Fix an omitted pair $p,q$ in different entries. The square matrix of retained coordinates of the first $m-2$ vectors is nonsingular. A nonzero term in its determinant supplies a different nonzero coordinate for each vector, using every retained prime. Consequently
$$
 \prod_{i=1}^{m-2}\|u_i\|_\infty\ge\prod_{\ell\notin\{p,q\}}s_\ell
       =\frac{R/E}{s_ps_q}.
$$
For $m=2$ both empty products are one. Combining with (2) and choosing the best pair gives (1). $\square$

## 3. The global exponent and explicit threshold

The prime $2$ divides exactly one entry. If all three entries exceed one, let $q$ be the smaller of the least primes in the two other entries. Then $q^2\le R/2$ because the two chosen entry minima are different and both divide $R/2$. Thus (1) may use $s_2s_q\le 2q\le\sqrt{2R}$. If one entry is one, the remaining odd entry is the only possible source of $q$. Its least prime gives the same bound if that entry has two different prime divisors. Otherwise the odd entry is $q^k$ with $k\ge2$ by the exclusion in Theorem 1, so $q\le\sqrt c$. In every allowed case,
$$
 \lambda(a,b,c)\le
 \max\left\{\sqrt{J},\;JE\max\left(\sqrt{2/R},\,2\sqrt c/R\right)\right\}.
 \tag{3}
$$
This choice of the omitted pair is the additional step beyond [P, Lemma 4.4].

For an explicit estimate on $E$, put $H=\log(abc)$ and $\theta(z)=\sum_{p\le z}\log p$. The elementary inequality $\theta(z)\le z\log4$ follows inductively for integer $z$: the product of primes in $(k,2k]$ divides $\binom{2k}{k}\le4^k$, and the product in $(k+1,2k+1]$ divides $\binom{2k+1}{k}\le4^k$ (the two central binomial coefficients are equal). Passing to $\lfloor z\rfloor$ proves it for real $z$. A prime contributes to $E$ only if $p\mid e_p$, in which case $e_p\ge p$. For any $z\ge1$ it follows that
$$
 \log E \le \theta(z)+\frac{1}{z}\sum_{p\mid abc} e_p\log p
 \le z\log 4+H/z .
$$
Set $z=\sqrt H$; here $H>1$ as $c>2$. Then $\log E\le(1+\log4)\sqrt H\le(1+\log4)\sqrt{3\log c}$. Also
$$
 J\le\sum_p|A_p|
    =\sum_{n=a,b,c} n\sum_{p\mid n} v_p(n)/p
    \le\frac{c\log c}{\log 2}
$$
because $a+b+c=2c$ and $\sum_{p\mid n}v_p(n)\le\log n/\log2$.

Assume $R\ge c^{1/M}$ and write $L=\log c\ge1$. The larger of the two powers of $c$ in $c\max\{\sqrt2c^{-1/(2M)},2c^{1/2-1/M}\}$ is $c^{3/2-1/M}$ for $M\ge1$. This power also dominates $\sqrt c$. The extra factors in (3) are bounded by $\exp(8\sqrt L)$: use $\log L\le\sqrt L$, $\log(2/\log 2)<2$ and $(1+\log4)\sqrt3<5$. Hence
$$
 \lambda(a,b,c)\le\exp(8\sqrt L)\,c^{3/2-1/M}.
 \tag{4}
$$
For any strict exponent margin this exhibits a computable additional cutoff.

For the specified $C_\eta$, take $M=1+t/2$ so that $\eta-(3/2-1/M)=t-(M-1)/M>t/2$. For $c>\operatorname{tow}_6(10^{15}N)$, the other branch of [O, Theorem A] forces $R\ge c^{1/M}$. The second bound in $C_\eta$ implies $\log c>(16/t)^2$ since $\log2>1/2$. Inequality (4) now gives the strict bound. A derivative attaining the promised bound can also be found by factoring $abc$ and enumerating integer vectors up to that norm, checking the two linear conditions; no efficient complexity is claimed. An arbitrary real $\eta>1/2$ follows by using a rational smaller exponent above $1/2$. This proves Theorem 1.

## 4. An exact family and the conditional optimal exponent

For the triple in Theorem 2 the supported primes are precisely $p,2,q$ with $q$ odd. Write $(u,v,w)$ for the corresponding prime values. The linear equation and nondegeneracy are
$$
 2pu=qv+2w,\qquad u\ne0 .
$$
Necessarily $v=2h$ with $h$ an integer. If $h=0$ then $w=pu$ and the norm is at least $p$. If $h\ne0$, the equation implies
$$
 (p+1)\max\{|u|,|v|,|w|\}\ge q .
$$
Since $q/(p+1)=(p-1)/2+1/(p+1)$, the least possible integer norm is at least $(p+1)/2$. It is attained by $u=(p-1)/2$, $v=2$, $w=-(p+1)/2$. This proves the exact minimum.

Apply Schinzel's Hypothesis H [SS] to $2x+1$ and $2x^2+2x+1$. They have positive leading coefficients and are irreducible (the quadratic has discriminant $-4$). At $x=0$ both are one, so their product has no fixed prime divisor. If Hypothesis H holds, the exact examples therefore occur at arbitrarily large $p$ and exclude every exponent $\eta<1/2$. Together with Theorem 1, this would identify the infimum of the admissible exponents as $1/2$, not decide the endpoint.

## 5. Unconditional lower examples from Gaussian primes

**Theorem 4.** The quantity $\limsup_{c\to\infty}\log\lambda(a,b,c)/\log c$, over Pasten's allowed triples, is at least $1/4$, without any use of abc or Hypothesis H. More precisely, there are arbitrarily large triples of the form
$
 (a,b,c)=(4q^2,p^2,p^2+4q^2),\qquad p,q,c\text{ prime},
$
with $\lambda(a,b,c)\gg c^{1/4}/\log c$. When $p,q$ are comparable, every triple of this form satisfies $\lambda(a,b,c)\ll c^{1/4}$.

*Proof.* Put $I_X=[X/4,X/3]$. Green and Sawhney [GS, Theorem 1.1] give a Mangoldt-weighted asymptotic
$
 \sum_{x,y}\Lambda(x)\Lambda(y)\Lambda(x^2+4y^2)W(x/X,y/X)
   \sim \kappa_4 X^2\int_{\mathbb R^2} W ,
$
where $\kappa_4>0$. Take a nonnegative nonzero smooth $W$, bounded by one and supported in $(1/4,1/3)^2$. Terms with either coordinate a proper prime power have cardinality $O(X^{3/2}\log X)$ before weights. If $p^2+4q^2=r^k$ is a proper prime power, its number of representations as a sum of two squares is at most $4(k+1)$ by the classical sum-of-two-squares formula. There are $O(X\log X)$ possible such $r^k\le X^2$. Even after the three Mangoldt weights, both contributions are $o(X^2)$. Thus there are $\gg X^2/(\log X)^3$ prime pairs in $I_X^2$ with $c=p^2+4q^2$ prime. In this box $5X^2/16\le c\le5X^2/9$. For large $X$ the primes $2,p,q,c$ are all different: in particular $p=q$ would give $c=5p^2$.

For an additive derivative of norm at most $V=\lfloor \varepsilon X^{1/2}/\log X\rfloor$, the equation
$
 4q^2u_2+8q u_q+2p u_p=u_c
$
forces $u_2=0$, since otherwise $4q^2$ is bounded above by $(8q+2p+1)V=O(XV)$. Fix $q,u_q,u_c$. If $u_c-8q u_q=0$, additivity gives $u_p=0$ and the norm bound then forces $u_q=u_c=0$. This is degenerate. Otherwise the integer $u_c-8q u_q$ has size $O(XV)$ and is divisible by $p\in I_X$; for sufficiently large $X$ it has at most one prime divisor in this range, since the product of two exceeds $(X/4)^2$. There are $O(XV^2/\log X)$ choices of $q,u_q,u_c$ by the prime-counting upper bound, so at most $O(\varepsilon^2 X^2/(\log X)^3)$ pairs admit a small nondegenerate derivative. Choose a fixed $\varepsilon>0$ small enough that this is at most half the lower bound supplied by [GS]. The surviving triples have unbounded $c$ and prove the lower estimate.

For the matching upper scale on this family, take $Q=\lceil\sqrt{\max(p,q)}\rceil$ and apply Dirichlet approximation to $4q/p$. One can choose integers $1\le v\le Q$ and $u$ with $|u+(4q/p)v|\le1/Q$. Take $u_2=0$, $u_p=u$, $u_q=v$ and $u_c=2pu+8qv$. When $p$ and $q$ are comparable all four values are $O(\sqrt{\max(p,q)})$. Degeneracy would give $p v=q u$, impossible since the distinct primes $p,q$ are coprime and $1\le v\le Q<q$ for all sufficiently large pairs with fixed comparability constants. This completes the proof. $\square$

## AI Usage

OpenAI Dot with Astra Max assistance developed and checked the reduction, searched for prior work and prepared the manuscript. The external mathematical inputs are identified in the statements and proof.

## References

[P] H. Pasten, [Arithmetic derivatives through geometry of numbers](https://arxiv.org/pdf/2106.16165#page=8), *Canadian Mathematical Bulletin* 65 (2022), 906–923, doi:10.4153/S0008439521000990. Conjecture 3.9, Lemmas 2.9 and 4.4, and Theorems 2.6 and 4.5.

[LM] R. Laniewski and K. Müller, [Pasten's arithmetic derivatives and the decomposition into gains](https://arxiv.org/pdf/2610.26490#page=6), arXiv:2610.26490v1, 19 October 2026, §4 and Figure 1. The preprint records the earlier implications between exponents; it does not give the omitted-pair improvement.

[O] OpenAI, [The abc conjecture](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf), preprint dated 11 December 2026, Theorem A. The [pinned TeX statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L123-L131) gives the rational bound used here.

[V] J. D. Vaaler, [A geometric inequality with applications to linear forms](https://doi.org/10.2140/pjm.1979.83.543), *Pacific Journal of Mathematics* 83 (1979), 543–553, central-section lower bound.

[SS] A. Schinzel and W. Sierpiński, [Sur certaines hypothèses concernant les nombres premiers](https://pldml.icm.edu.pl/pldml/element/bwmeta1.element.bwnjournal-article-aav4i3p185bwm), *Acta Arithmetica* 4 (1958), 185–208, Hypothesis H. Used only for the optional sharpness statement.

[GS] B. Green and M. Sawhney, [Primes of the form $p^2+nq^2$](https://arxiv.org/pdf/2410.04189v3#page=1), arXiv:2410.04189v3, 6 June 2026, Theorem 1.1 with $n=4$. Used only for the unconditional lower examples, not for Theorem 1.
