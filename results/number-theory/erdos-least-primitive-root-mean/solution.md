# Finite means for least primitive roots (Erdős, 1961; Elliott–Murata)

Written by Alexey Kravatskiy.  
Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## 1. The question and theorem

Let $g(p)$ and $G(p)$ be, respectively, the least positive integer and the least prime that generate $\mathbb F_p^\times$. Erdős already asks for the analogue of his nonresidue mean for the least primitive root in the bottom paragraph of [*Számelméleti megjegyzések I* (1961), p.11](https://www.renyi.hu/~p_erdos/1961-23.pdf#page=2). In his English restatement he writes:

> It seems very hard to prove that
>
> $$
> \sum_{p<x}r(p)=(1+o(1))\frac{cx}{\log x}.
> $$
>
> [Erdős (1965), p.233](https://www.renyi.hu/~p_erdos/1965-17.pdf#page=39). See the [original conjecture (1) on p. 10 of Murata (1996)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0958-2.pdf#page=1) and Elliott–Murata's [joint 1997 paper, opening (1.1)](https://doi.org/10.1112/S0024610797005310). Fan and Pollack's [2025 published article, end of §1](https://doi.org/10.1112/mtk.70055) says explicitly that the ordinary mean is not known even assuming GRH. Their own solved dual problem fixes a base $g$ and minimizes the modulus $p$; we fix the modulus and minimize the base.

**Theorem.** Under the extended Riemann hypothesis for Dedekind zeta functions and primitive Dirichlet $L$-functions, each of $g(p),G(p)$ has a finite positive limiting mean over primes $p$ sampled in increasing order. In fact every fixed positive real moment converges. More strongly, for every $A>0$ there is a constant $C_A$ such that, uniformly for large $x$ and every $y\ge2$,
$$
 \#\{p\le x:G(p)>y\}\le C_A\pi(x)y^{-A}. \tag{1}
$$
The two ERH inputs are precisely the statements in [OpenAI math family 384, source commit 0a7d702ba75db81ba09de7600adeefcd637588c1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md), released December 12, 2026; see [Sutherland's independently replayed Lean challenge statements](https://math.mit.edu/~drew/erh/). The implication in this note has not been formalized. One can state the classical conditional implication independently of the 2026 proof status.

## 2. Analytic preliminaries and parameters

By [Martin, Acta Arith. 80 (1997), 277–288, Corollary 3.1](https://arxiv.org/pdf/math/9807104#page=2), under Dirichlet GRH the *least prime* primitive root satisfies
$$
  G(p)\ll [\omega(p-1)\max\{1,\log\omega(p-1)\}]^4(\log p)^2\ll (\log(2p))^6 .
$$
The final step uses $(\omega(n)+1)!\le n$ and the elementary factorial lower bound. Martin also attributes the prime-case bound to Shoup. Hence to prove (1) it is enough to take $y\le C(\log(2x))^6$ for an absolute $C$. Choose $u=1/16$ and $L=\lfloor y^u\rfloor$, and henceforth assume $y\ge Y_0$ for a fixed sufficiently large number allowed to depend on $A$. Let $\mathcal Q=\{q\text{ prime}:L<q\le y\}$, $J=|\mathcal Q|\asymp y/\log y$. Only primes $p>y$ need be analyzed: the $O(y)$ smaller primes have count $o(\pi(x)y^{-A})$ uniformly in this range. For such $p$, all tested $q$ are units modulo $p$.

We use [Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem*, Theorem 1.1](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=4). For finite Galois $K/\mathbb Q$ of degree $n$, absolute discriminant $D$, and a conjugacy class, its count is its Haar probability times $\operatorname{Li}x$, with error at most $O(\sqrt x(\log |D|+n\log x))$. This weaker form follows directly from (1.3). It therefore gives error $O(n\sqrt x(\log |D|+n\log x))$ for any conjugacy-invariant real function bounded by $1$, by summing the errors for single classes. For completely split primes the single-class bound suffices. Mertens' theorem is only used for the lower bound on the conditional density of surviving the small obstructions.

We use the following elementary estimates for discriminants. With base $F=\mathbb Q(\zeta_m)$ the root discriminant is at most $m$. Adjoining a positive real root of $X^k-a$, $a\in\mathbb Z_{>0}$, increases the logarithm of the root discriminant by at most $k\log k+(k-1)\log a$. Indeed the discriminant of the monic minimal polynomial divides that of $X^k-a$, since the latter factors into monic integral polynomials, and its order discriminant bounds the corresponding relative field discriminant. Taking norms and using the tower formula proves the asserted bound. This also shows ramification occurs only at primes dividing $m\prod ka$ for a tower of these adjunctions.

Fix a positive integer $r$ large in terms of $A$ (for instance $r>32(A+2)$) and $\eta=1/(100(r+1))$. For all sufficiently large $x$, $L<x^\eta$ uniformly in $y\le C(\log(2x))^6$. A prime $q\in\mathcal Q$ is a primitive root exactly when it passes the tests “not an $\ell$th power” for every prime $\ell\mid p-1$. These obstructions are treated in three ranges.

## 3. Small obstructions: almost every prime has many candidates left

Put $m=\prod_{\ell\le L,\ \ell\ {\rm prime}}\ell$. Define $X_q(p)=1$ if $q$ is not an $\ell$th power modulo $p$ for every $\ell\le L$ dividing $p-1$, and set
$$
  \delta(p)=\prod_{\substack{\ell\le L\\\ell\mid p-1}}(1-1/\ell).
$$
Mertens' product theorem gives $\delta(p)\gg(\log(2L))^{-1}$ for all $p$.

For every tuple of $j\le2r$ *distinct* $q_i\in\mathcal Q$, use the splitting field
$$
  K=\mathbb Q(\zeta_m,q_1^{1/m},\ldots,q_j^{1/m}).
$$
Because each $q_i>L$, it is unramified in the field generated by earlier radicals, by the discriminant support above. $X^m-q_i$ is Eisenstein at every prime over $q_i$ of that field (normalized valuation of $q_i$ is $1$). The extension degree at each step is $m$. Thus for each fixed cyclotomic restriction $a\in(\mathbb Z/m)^\times$ the lifts are in bijection with all tuples $t\in(\mathbb Z/m)^j$, given by the factors $\zeta_m^{t_i}$ in the action on the radicals. For an active $\ell$ ($\ell\mid m,\ a\equiv1\bmod\ell$), $q_i$ is an $\ell$th power modulo $p$ exactly when $t_i=0\bmod\ell$: $p$ fixes all $\ell$th roots of unity and $p$ is unramified in the splitting field. Consequently the $X_{q_i}$ are independent Bernoulli variables of mean $\delta(a)$ in each Frobenius fibre over $a$. As class functions they are conjugacy invariant: zero versus nonzero of an $\ell$-coordinate when $a\equiv1\bmod\ell$ records whether Frobenius fixes a root of a split-reduction binomial, equivalently all its roots.

Since $\log m=O(L)=O((\log x)^{6/16})$, the degrees and logarithms of discriminants of all the fields used here are $x^{o(1)}$, uniformly in $y$ and the tuple for fixed $r$; this follows also from the crude tower bound in §2. Effective Chebotarev permits averaging each monomial in the variables $X_q-\delta$ with error $x^{1/2+o(1)}$. Omitting $p\le y$ adds at most $O(y)$ per bounded monomial. In the exact model the expectation of such a monomial is zero if any distinct index appears with exponent one, by conditioning on the cyclotomic restriction; otherwise its magnitude is at most $1$. Expanding the moment therefore gives
$$
 \sum_{y<p\le x}\left(\sum_{q\in\mathcal Q}(X_q(p)-\delta(p))\right)^{2r}
 \ll_r J^r\operatorname{Li}(x)+J^{2r}x^{1/2+o(1)}.
$$
There are $O_r(J^r)$ tuples with no singletons, since they have at most $r$ distinct entries. Markov's inequality now yields
$$
 \frac{\#\{y<p\le x:\sum_qX_q(p)<\tfrac12\delta(p)J\}}{\pi(x)}
 \ll_r \frac{(\log(2L))^{2r}}{J^r}+x^{-1/2+o(1)}. \tag{2}
$$
Outside this exceptional set at least $cJ/\log(2L)$ candidates remain, for an absolute $c>0$.

## 4. Middle obstructions: joint failures save a power for every tested base

Call $q\in\mathcal Q$ middle-bad at $p$ when some prime $L<\ell\le x^\eta$ divides $p-1$ and $q$ is an $\ell$th power modulo $p$. For distinct $q_1,\ldots,q_r$, assign one $\ell_i$ in this range to each. The corresponding simultaneous obstruction is complete splitting of $p>y$ in
$$
 E=\mathbb Q\bigl(\zeta_{\prod_{\ell\text{ distinct}}\ell},q_i^{1/\ell_i}:1\le i\le r\bigr).
$$
There is no exceptional ramification of a prime satisfying all the assigned obstructions: $p\ne q_i$ since $p>y$, and $\ell_i\mid p-1$ implies $p\ne\ell_i$. Conversely the unramified split primes satisfy every condition, since splitting of the cyclotomic field gives $p\equiv1\bmod\ell_i$, and splitting of the binomials is equivalent to the required residue condition.

If $s_\ell$ bases were assigned the same $\ell$, then the corresponding $\ell$-Kummer field over the cyclotomic base has degree $\ell^{s_\ell}$, including when one tested base equals a prime dividing the cyclotomic modulus. Indeed the only possible relation $\prod q_i^{b_i}\in F^{\times\ell}$ in the abelian cyclotomic base $F$ would make its positive real $\ell$th root lie in $F$. Its field is a real normal extension of $\mathbb Q$; as $\ell$ is odd, that binomial has only one real root, so the root is rational. Unique factorization forces all $b_i=0\bmod\ell$. The $\ell$-power-degree extensions for distinct $\ell$ are Galois and of pairwise coprime degrees, hence their degrees multiply over $F$. Thus
$$
  [E:\mathbb Q]=\prod_{\ell\ {\rm distinct}}(\ell-1)\ell^{s_\ell}. \tag{3}
$$
The assigned $\ell$'s need not be distinct. For each of the finitely many partitions of the indices according to equal assignments, summing reciprocals of (3) and dropping the distinctness restriction on the blocks is bounded by the product of $\sum_{\ell>L}((\ell-1)\ell^s)^{-1}\ll_s L^{-s}$ for the block sizes $s$. The total main term over assignments is $\ll_r L^{-r}\operatorname{Li}x$.

For every assignment $n_E\le x^{2r\eta}$ and $\log|D_E|\ll_r x^{(2r+1)\eta}\log x$ by §2: the cyclotomic modulus is at most $x^{r\eta}$, each polynomial exponent is at most $x^\eta$, and $q_i\le y$. Summing Chebotarev's single-class error over at most $x^{r\eta}$ assignments gives $O_r(x^{1/2+(3r+1)\eta}\log x)=O_r(x^{3/5})$, uniformly. Therefore
$$
 \#\{y<p\le x:\ q_1,\ldots,q_r\text{ all middle-bad}\}
 \ll_r L^{-r}\operatorname{Li}x+x^{3/5}.
$$
It follows, by summing over $r$-element subsets of candidates and dividing by the number of such subsets among at least $cJ/(2\log(2L))$ middle-bad candidates, that
$$
 \frac{\#\{y<p\le x:\text{at least }cJ/(2\log(2L))\text{ candidates middle-bad}\}}{\pi(x)}
 \ll_r \left(\frac{\log(2L)}{L}\right)^r+x^{-2/5+o(1)}. \tag{4}
$$
The choice $y\ge Y_0(r)$ ensures the threshold is at least $2r$.

## 5. Large obstructions: a single large index cannot spoil many independent small primes

Call a candidate large-bad when a prime $\ell>x^\eta$ dividing $p-1$ makes it an $\ell$th power. At most $1/\eta$ distinct such $\ell$ divide $p-1$. If at least $cJ/(2\log(2L))$ candidates are large-bad, one assigned $\ell$ must spoil at least $R=\lceil 2/\eta\rceil$ of them once $Y_0$ is large enough; $J/\log L$ grows unboundedly. Choose these distinct $q_1,\ldots,q_R$. They generate a subgroup of size $\le(p-1)/\ell\le x^{1-\eta}$. This is a joint statement in $R$ bases and is the reason no separate estimate in the classical near-$\sqrt x$ range is needed.

Let $H=\lfloor x^{(1-\eta)/R}\rfloor+1$. Among the $(H+1)^R>x^{1-\eta}$ products $\prod q_i^{a_i}\pmod p$ for $0\le a_i\le H$, two coincide. For their nonzero exponent difference $v\in[-H,H]^R\cap\mathbb Z^R$, $p$ divides the nonzero integer
$$
  \prod_i q_i^{\max(v_i,0)}-\prod_i q_i^{\max(-v_i,0)}.
$$
Nonzero follows from unique factorization, since $v\ne0$ and the bases are distinct rational primes. Its logarithmic absolute value is at most $RH\log y$. Multiplying these nonzero integers over the $O_R(H^R)$ possible nonzero $v$ shows that the total number of distinct primes arising for this fixed set of bases is $O_R(H^{R+1}\log y)$, by dividing the log of the absolute product by $\log 2$. Summing over at most $y^R$ choices, and using
$$
 (1-\eta)(1+1/R)\le (1-\eta)(1+\eta/2)<1-\eta/2,
$$
gives $O_{r}(x^{1-\eta/2}y^R\log y)$ exceptions. Since $y\le C(\log(2x))^6$, their normalized number is $O_r(x^{-\eta/2+o(1)})$. This is the elementary short multiplicative relation argument underlying rank-based order bounds; its role here is uniform control of a shared large obstruction, not the assertion that a large generated group has one primitive generator among the listed bases.

## 6. Uniform tail and means

If $G(p)>y$, all candidates that passed small tests must be middle- or large-bad. Either (2) holds or there are at least $cJ/\log(2L)$ small-test survivors, so one of (4) and the exception of §5 applies. Thus the normalized number is
$$
 \ll_r \frac{(\log(2L))^{2r}}{J^r}
       +\left(\frac{\log(2L)}{L}\right)^r
       + x^{-\eta/2+o(1)} .
$$
This is $O_A(y^{-A})$ for the chosen $r$, since $J\asymp y/\log y$, $L=\lfloor y^{1/16}\rfloor$, and $y$ is at most a fixed power of $\log x$. Restore $p\le y$, absorb bounded $y<Y_0$ into the constant, and use the pointwise cap for larger $y$. This proves (1).

For each fixed integer $n$, the density of $g(p)>n$ (and $G(p)>n$) exists by finite simultaneous Artin densities under ERH: apply finite inclusion–exclusion to the integer bases $2,\ldots,n$ (or the prime bases $\le n$), omitting squares which cannot be primitive at odd $p$. See [Matthews, Acta Arith. 29 (1976), 113–146](https://doi.org/10.4064/aa-29-2-113-146) and Elliott–Murata §4. For least prime primitive roots, Paszkiewicz and Schinzel also give the explicit fixed-value densities in [Math. Comp. 71 (2002), 1307–1321](https://doi.org/10.1090/S0025-5718-02-01370-4). Alternatively this existence does not require the full simultaneous theorem: truncate the obstruction primes at a fixed $T$. The resulting finite Frobenius events have densities by ordinary Chebotarev. For each one of the finitely many nonsquare fixed bases $b$, the density of its truncated true/full false event is the difference of the finite truncation density and the Hooley density $A(b)$; Hooley’s theorem identifies $A(b)$ with the limit of the truncation densities as $T\to\infty$, by its absolutely convergent splitting-field series. The error for any finite Boolean combination is at most the sum of those differences, which vanishes when $T\to\infty$.

Since $g(p)\le G(p)$, (1) bounds both tails uniformly. For $f=g,G$ and $s>0$, use
$$
 \frac1{\pi(x)}\sum_{p\le x}f(p)^s
  =\sum_{n\ge0}((n+1)^s-n^s)\frac{\#\{p\le x:f(p)>n\}}{\pi(x)} .
$$
For $A>s$ the series is dominated by a summable sequence independent of large $x$. The limiting mean (and each moment) is the corresponding series of finite-event densities, finite and positive. The constant $s=1,\ f=g$ is the conjectured first moment; no numerical value is needed to prove existence, and we do not claim a new computation of the approximate value reported in 2025. This treatment is for prime moduli, not $p^2$ or $2p^2$; a Wieferich obstruction at those moduli is outside the proof.

## Related Work

- Erdős 1961 p.11 and 1965 p.233 (above); Burgess and Elliott, [Mathematika 15 (1968), 39–50](https://doi.org/10.1112/S0025579300002357), classical logarithmic average bound.
- Murata, [Astérisque 198–200 (1991), pp. 253–257](https://www.numdam.org/item/?id=AST_1991__198-199-200__253_0), §3, notes first moments not obtained assuming GRH. Murata’s 1996 [summary, p. 12, Hypothesis A](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0958-2.pdf#page=3) explicitly isolates the near-$\sqrt x$ obstruction for a *single* tested base. Elliott–Murata [J. London Math. Soc. 56 (1997), 435–454](https://doi.org/10.1112/S0024610797005310) study fixed value distributions and moments $s<1/2$ under GRH; the present tail addresses the missing uniform integrability at $s=1$ and higher.
- K. R. Matthews [1976](https://doi.org/10.4064/aa-29-2-113-146), finite simultaneous Artin densities; Pappalardi's [1993 thesis, Appendix A, pp.86–87](https://papparnta.github.io/pappa/papers/PhDthesis.pdf#page=89) already uses the short-relation bound $O(t^{1+1/r})$ for the exceptional primes for a rank-$r$ subgroup at order threshold $t$, and his [J. Number Theory 57 (1996), 207–222](https://doi.org/10.1006/jnth.1996.0044) develops the group-order problem. His [1993 thesis §4.3, Theorem 4.13](https://papparnta.github.io/pappa/papers/PhDthesis.pdf#page=83) also already gives an asymptotic for the existence of a primitive root among the first $j$ odd primes, with an error $O(x(\log\log x)C_2^j/\log^2 x)$; it is not small enough to obtain uniform integrability at the pointwise polylog cap. Pappalardi, [Canad. Math. Bull. 38 (1995), 465–468](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C222563D11CB0DBA8F0B23601F385B98/S0008439500018610a.pdf/on-minimal-sets-of-generators-for-primitive-roots.pdf#page=1), studies how many small primes jointly generate, not the least single generator. Do not ascribe the elementary collision lemma itself as novel. Martin [1997, Cor. 3.1](https://arxiv.org/pdf/math/9807104#page=2) supplies the pointwise cap, not the mean.
- Fan–Pollack [2025, end of §1](https://arxiv.org/html/2505.05601v2#S1) explicitly leaves the $g(p)$ mean open even under GRH. Their theorem averages the *least prime modulus possessing a specified primitive base*, the opposite quantifier. Ford–Gabdullin–Granville [JTNB 38 (2026), Theorem 1.1](https://doi.org/10.5802/jtnb.1355) establish a pointwise improvement over exponent $1/4$ on a density-one family of moduli, not a bounded limiting mean. Garcia [arXiv:2612.21505](https://arxiv.org/abs/2612.21505) studies how many primitive roots two related prime moduli have, not the least primitive root.
- V. Vojdanovski's recent [Hexagon Artin–Matthews claim, 2611.00341v1, Theorem 1.1](https://hexagonmath.org/pdf/2611.00341v1) concerns positive lower density for fixed prescribed simultaneous bases, not the growing list tail or moment. The OpenAI October 2026 primitive-root papers concern fixed-base Artin infinitude and simultaneous lower bounds, while our analytic dependency is the December ERH. Scoped exact searches did not locate a current proof of (1) or of the first moment; not a claim of exhaustive priority.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the tail argument, checked the original and recent results, and drafted the manuscript. No Lean formalization is claimed for this proof.
