# Radicals of $1+a^m+b^n$ (2016)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Proof via reduction.** The arithmetic input is the effective truncated Vojta inequality.

## Abstract

The radical of $1+a^m+b^n$ is effectively at least a constant times $\max(a^m,b^n)^{1-\varepsilon}$ for fixed multiplicatively independent integer bases $a,b>1$, even after excluding any fixed set of primes. Without independence the exponent $1-\varepsilon$ still holds outside two explicit square families, on which $1/2-\varepsilon$ is optimal in general. For any fixed prime set, the part supported there is at most a computable constant times $\max(a^m,b^n)^\varepsilon$, answering Bugeaud's Problem 4.2 for $1+2^m+2^n$. The sharp radical estimate also recovers effective linear growth for the greatest prime factor of $1+2^m+3^n$ in Problem 4.4, already implied by an effective many-term radical bound. We also prove effective finiteness of $1+a^m+b^n=y^q$, simultaneously for all $q\ge2$ over each fixed number field, apart from the explicitly parametrized square families.

## Original questions

Bugeaud proved an effective lower bound for the greatest prime factor of $1+a^m+b^n$ when $a,b$ share a prime divisor, which does not cover $a=2,b=3$. In [Problem 4.4, p. 9 of the September 2016 preprint](https://arxiv.org/pdf/1609.07926v1#page=9), published in *Osaka J. Math.* **55** (2018), 315–324, he asked:

> Give an effective lower bound for the greatest prime factor of $2^m+3^n+1$ in terms of $\max\{m,n\}$.

On the same page, Problem 4.2 asks for a computable $m_0$ such that $[2^m+2^n+1]_{\{3,5\}}\le 2^{3m/4}$ whenever $m>m_0$ and $m>n>0$.

## Theorem

For fixed integers $a,b>1$, finite $S$ consisting of rational primes, and rational $\varepsilon>0$, there is a computable $C\ge0$ such that for every $m,n\ge0$,
$$
 \log\operatorname{rad}_S(1+a^m+b^n)
 \ge(\kappa-\varepsilon)\max(m\log a,n\log b)-C,
 \quad
 \kappa=
 \begin{cases}
 1/2 &\text{if }a^{2m}=4b^n\text{ or }b^{2n}=4a^m,\\
 1&\text{otherwise.}
 \end{cases}
$$
For independent bases one may take $\kappa=1$ everywhere, adjusting $C$. Here $\operatorname{rad}_S(N)=\prod_{p\mid N,\ p\notin S}p$, whereas $[N]_S=\prod_{p\in S}p^{v_p(N)}$. Without any independence assumption there is also a computable $C'\ge0$ such that
$$
 \log[1+a^m+b^n]_S\le \varepsilon\max(m\log a,n\log b)+C'
$$
for every $m,n\ge0$.

## Proof

We apply the degree-one statement of OpenAI's [effective truncated Vojta inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). The positive heights and fixed data below provide exactly the required line-bundle presentations. The TeX proof includes the effective height comparison used to enumerate points on log-general-type curves.

**1. Plane inequality.** Enlarge $S$ to include the divisors of $ab$. Put $u=a^m$, $v=b^n$, $H=\max(\log u,\log v)$, and $P=[u:v:1]$. On $\mathbb P^2$ use the four lines $U,V,W,U+V+W=0$. Their divisor has simple normal crossings and its log canonical line bundle is $\mathcal O(1)$, whose height is $H$. Outside $S$ the coordinates are units. The only possible contact is with the fourth line and the truncated count is precisely $\log\operatorname{rad}_S(1+u+v)$. Hence the desired bound with $\kappa=1$ holds outside a computable closed set of dimension at most one. Since $\log N-\log[N]_S\ge\log\operatorname{rad}_S(N)$ and $\log N\le H+\log3$, so does the fixed-prime part bound.

**2. Exceptional curves.** Finite components and singular points have computable height bounds. Normalize each geometric curve meeting the coordinate torus over a computed finite field extension, enlarged to split the reduced inverse image $B$ of the coordinate triangle. The other boundary line has no positive points. The normalization is an isomorphism over the nonsingular locus. Its map and boundary inclusions spread out away from a computable finite set of primes, so the lifts avoid $B$ outside that set. If $2g-2+\deg B>0$, apply Theorem A to the smooth projective curve with reduced boundary $B$ and its ample log canonical bundle as both $K+B$ and $A$. The contact count is zero; away from a computable finite set the log-canonical height is bounded. Present that line bundle $L$ as $L^{j+1}\otimes(L^j)^{-1}$, with $L^j$ very ample. The equality $(L^{j+1})^j=(L^j)^{j+1}$ compares the two projective heights effectively: use product tuples of sections and homogeneous Nullstellensatz identities for either base-point-free tuple in their joined image. Then enumerate bounded-height points by bounding the coefficients of the minimal polynomials of their coordinate ratios.

**3. Two punctures.** In every remaining case a nonconstant unit $u$ or $v$ needs both a zero and a pole. Thus $g=0$ and $\deg B=2$. The split punctures are $0,\infty$ in a parameter $t$; one has $u=\alpha t^i$ and $v=\beta t^j$, with $t$ a unit away from a fixed finite set of places. For independent bases and $ij\ne0$, $a^{jm}b^{-in}=\alpha^j\beta^{-i}$ determines at most one pair by taking prime valuations. The pair, if any, is computed by rationality and rank-two linear system checks. When one exponent is zero the restriction $f(t)=1+u+v$ is a binomial in $t$. In the general case combine repeated exponents: cancellation is impossible at a positive point because $1+u$, $1+v$, and $u+v$ are all positive. Write $f=t^l g(t)$ with $l=\min(0,i,j)$ and $g$ of degree $d=\max(0,i,j)-l>0$ and nonzero constant coefficient. A binomial has $d$ distinct roots. A trinomial $A_0+A_1t^e+A_2t^d$, $0<e<d$, has no root of multiplicity above two: its derivative divided by $t^{e-1}$ has simple nonzero roots. Thus $g$ has at least $d/2$ distinct nonzero roots. In fact the only drop at dependent-base power-points on a two-puncture component occurs in the listed square families. The bases are powers of one integer $c>1$. If such a point occurs at $t_0$, rescale $s=t/t_0$, shift the least exponent to zero, and divide by its coefficient. The resulting coefficients $1,A,B$ are integer powers of $c$, including possible negative powers, as ratios of $1,u(t_0),v(t_0)$. Write $g_0=\gcd(e,d)$, $E=e/g_0$, $D=d/g_0$. At a double root $x=s^{g_0}\ne0$, $A x^E=-D/(D-E)$, $B x^D=E/(D-E)$, hence
$$
 \frac{B^E}{A^D}=(-1)^D\frac{E^E(D-E)^{D-E}}{D^D}.
$$
Positivity gives $D$ even. The numerator and denominator are coprime and both exceed $1$ except when $D=2,E=1$. Thus the right side cannot be a power of $c$ except in that case. The quadratic then has zero discriminant: the middle monomial squared is four times the product of the others. This identity persists before rescaling, giving $u^2=4v$, $v^2=4u$, or $4uv=1$ (impossible here). No search for $t_0$ is needed; the multiplicity and identities are algebraic tests. Thus $r=d$ outside the square families and $r\ge\kappa d$ at all relevant points.

**4. One-dimensional inequality.** On $\mathbb P^1$ use the boundary given by $0,\infty$ and those $r$ roots, after extending the field to split them. The log-canonical height is exactly $r\,h(t)$ in its Veronese presentation. Exclude finitely many additional places so the roots are separated and units, and the polynomial leading coefficient is a unit. Root contact then implies positive valuation of the rational integer $f(t)$; the total normalized contact weight over a rational $p$ is at most $\log p$, even at ramified primes, by summing the residue degrees. There is no contact with $0,\infty$. Apply Theorem A with tolerance $\varepsilon d$ to obtain
$$
 \log\operatorname{rad}_S(f(t))\ge(r-\varepsilon d)h(t)-C_2.
$$
The monomial map $[\alpha t^i:\beta t^j:1]$ has degree-$d$ homogeneous coordinates, without common zeros, giving $H\le d h(t)+C_3$. Absorb the finite exceptional points of $\mathbb P^1$ and combine all the constants. This proves the radical bound.

**5. The fixed-prime part.** Write $f=a_dt^l\prod_\rho (t-\rho)^{e_\rho}$. Apply Theorem A separately to each three-mark divisor $0,\infty,\rho$, with tolerance $\varepsilon$. Each root's count is at least $(1-\varepsilon)h(t)-C_\rho$ off a finite computable set. Weight these counts by the root multiplicities $e_\rho$. At a nonexcluded place all $\rho,t,a_d$ are units; the sum of the weighted contact indicators is at most the ordinary valuation of $f(t)=N$. Over $p\notin S$, the sum of normalized ordinary valuations is at most $v_p(N)\log p$, since $\sum_{w\mid p}e(w/p)f_w=[F:\mathbb Q]$. As $\sum_\rho e_\rho=d$, we obtain
$$
 \log N-\log[N]_S\ge(1-\varepsilon)d h(t)-C_4\ge(1-\varepsilon)H-C_5,
$$
and the desired fixed-prime part bound follows. Root multiplicities only enter this part bound, not the radical estimate.

The upper bound $\log\operatorname{rad}_S(f(t))\le H+\log3$ makes exponent $1$ optimal; $1+2^{2n-2}+2^n=(1+2^{n-1})^2$ makes $1/2$ optimal in general.

## Consequences

* **Problem 4.4.** Since $\sum_{p\le x}\log p\le 4x$, the independent-base bound gives $P^+(1+2^m+3^n)\ge(\log2)\max(m,n)/16$ beyond a computable threshold.
* **Problem 4.2.** Use $a=b=2$, $S=\{3,5\}$, and $\varepsilon=1/4$. The fixed-prime part bound gives $\log[N]_S\le(1/4)m\log2+C'$ for $m>n$, hence $(3/4)m\log2$ beyond a computable $m_0$. In fact the same result holds for any positive exponent in place of $3/4$.
* **All power exponents.** Fix $a,b,K$ and include the ramified rational primes in $S$. If $N=1+a^m+b^n=y^q$, $q\ge2$, each $p\notin S$ has $q\mid v_p(N)$, so $\log\operatorname{rad}_S(N)\le(H+\log3)/q$. With $\varepsilon=1/12$ the coefficient $1/2-\varepsilon$ bounds $H$ effectively for $q\ge3$; $1-\varepsilon$ does so for $q=2$ off the two square families. For every resulting $N>1$, take $p\mid N$ and a place above it to get $q\le[K:\mathbb Q]\log N/\log2$, then factor finitely many $Y^q-N$ over $K$. On the square families the solutions are $q=2,a^{2m}=4b^n,y=\pm(1+a^m/2)$ and $q=2,b^{2n}=4a^m,y=\pm(1+b^n/2)$. Taking prime valuations gives linear integer equations for $m,n$ and explicit parametrizations. Independent bases make these families finite as well. This is a finite computation plus explicit families, not an executed list.

## Related work

- [Zannier (2004), p. 1](https://www.numdam.org/item/RSMUP_2004__112__1_0.pdf#page=1) presents $y^2=1+2^m+3^n$ as a motivating case of integral points on the complement of two lines and a conic. [Corvaja–Zannier (2005)](https://doi.org/10.1016/j.ansens.2004.09.003) treat fixed exponents in other cases.
- [Bennett–Bugeaud–Mignotte (2013), Theorem 2](https://numdam.org/item/ASNSP_2013_5_12_4_941_0/) assumes a common divisor of the bases in its effective prime-exponent bound. Bugeaud's Theorems 1.1 and 1.2 give, respectively, an ineffective subpower part bound for fixed digit count and an effective part bound with a fixed exponent below $1$ for three digits. His Theorem 4.3 assumes a common divisor in its greatest-prime-factor bound. [Evertse (1984), Theorem 2, (14), p. 228](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5) already gives the subpower exponent ineffectively: use $(1,a^m,b^n)$, whose unit-coordinate factors are $1$ by the product formula and whose subsums are positive; the product of norms of the sum over the desired finite primes is $[N]_S^{-1}$. [Bugeaud–Evertse (2017), Theorems 1.1–1.2](https://doi.org/10.1112/S0025579317000298) treat one-index recurrences. The effective constant at any positive exponent in the two-index setting is the added assertion here.
- [Ganz, Hexagon 2612.01836v1, Proposition 13.5](https://hexagonmath.org/pdf/2612.01836v1#page=80), under his stated arithmetic hypothesis, bounds the logarithmic height of minimal vanishing sums by a constant times their logarithmic radical plus an additive constant. The [effective rational version in MathNotSlop's Shorey note, §2](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/number-theory/shorey-sparse-polynomial-powers/solution.md) applies to $(1,a^m,b^n,-(1+a^m+b^n))$: it is primitive, and all three positive entries are needed to cancel the negative one. Its radical divides $\operatorname{rad}(ab)\operatorname{rad}(1+a^m+b^n)$, so this already implies the effective linear scale of Problem 4.4. The unspecified four-term coefficient does not give the sharp radical exponents or the effective subpower part bound. It does give an effective cutoff for $q$: after absorbing the ramified primes into the constant, the bound reads $H\le B+C_4(H+\log 3)/q$ with computable $B,C_4$. Large $q$ therefore bounds $H$, and a positive valuation of $1+a^m+b^n$ bounds $q$ on that finite box.
- The project's [effective torus-cover note (15 December 2026), Theorem 1](https://github.com/alexlegeartis/MathNotSlop/blob/main/results/number-theory/effective-hilbert-torus/solution.md) covers each fixed $q$. Together with the preceding cutoff, it gives an alternative algorithm for the power values. Our estimates also identify the two square families explicitly. The new reduction uses [OpenAI's Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271) as an external input.

## AI usage

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the reduction, checked the primary sources, and drafted the proof.

## AI reviewers

A separate OpenAI Dot review checked the arithmetic input, the finite height comparison, the exceptional curve analysis, and the consequences. This is written mathematics, not a Lean formalization.
