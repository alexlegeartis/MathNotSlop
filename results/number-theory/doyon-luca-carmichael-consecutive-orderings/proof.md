::: slopquestion
Do all strict orderings of consecutive Carmichael $\lambda$-values occur with asymptotic density 1/t!, and what happens if a simultaneous ordering of the Euler $\phi$-values is required?
:::

# Joint fluctuation and ordering theorem

Let $L=\log\log x,\ u=L^2,\ z=x^{1/u},\ Y=L/(\log L)^4,\ Z=L(\log L)^4$. Use $q$ for primes and $d,e$ for prime powers in von Mangoldt sums. For independent $B_q\sim\operatorname{Bernoulli}(1/q)$, $q\le z$, let $$N_d=\sum_{\substack{q\le z\\q\equiv1\bmod d}}B_q,\quad
 D=\sum_{d\ge2}\Lambda(d)(N_d-1)_+,\quad \mu_x=\mathbb E D.$$ These sums are finite. The centering is explicit: $$\mu_x=\sum_{d\ge2}\Lambda(d)\left[
 \sum_{\substack{q\le z\\q\equiv1\bmod d}}\frac1q-1+
 \prod_{\substack{q\le z\\q\equiv1\bmod d}}(1-1/q)\right].$$ Put $F(q)=\sum_{d\le Y,d\mid q-1}\Lambda(d)$ and $V_x=\sum_{q\le z}F(q)^2(1/q-1/q^2)$. For a uniform integer $n\le x$ and fixed distinct nonnegative shifts $h_1,\ldots,h_t$, $$V_x\sim\tfrac32 L(\log L)^2,\qquad
 \left(\frac{\log((n+h_i)/\lambda(n+h_i))-\mu_x}{\sqrt{V_x}}\right)_{i=1}^{t}
 \Longrightarrow (G_1,\ldots,G_t),$$ with independent standard normal $G_i$. Also jointly $$\left(\frac{\phi(n+h_i)}{n+h_i}\right)_i
 \Longrightarrow (X_i)_i,\qquad
 X_i=\prod_p(1-1/p)^{\mathbf1[R_p\equiv-h_i\bmod p]},$$ where the $R_p$ are independent uniform residues modulo their respective primes, and the limiting vectors $G$ and $X$ are independent. In particular every strict ordering of the Carmichael values has density $1/t!$. With the source's notation for permutations $a,b$ of $\{1,\ldots,t\}$, $$\frac{S_2(x)}x\longrightarrow\frac1{t!}\Pr(X_{b(1)}<\cdots<X_{b(t)}).$$ We prove that these constants depend on $b$ already for $t=3$.

# Prime harmonic estimates

Write $H_w(d)=\sum_{q\le w,q\equiv1\bmod d}1/q$. Uniformly for $d\ge2$, $H_x(d)\ll L/\phi(d)$, by Brun--Titchmarsh and partial summation; the initial range $d<q\le2d$ has at most one possible $q$. For $d\le\sqrt z$, $H_x(d)-H_z(d)\ll(1+\log u)/\phi(d)$, by the same integration with $\log(t/d)\ge\tfrac12\log t$ on $t\ge z$. For $d\le Y^2$, $$H_z(d)=(1+o(1))L/\phi(d)$$ uniformly: split at $W=\exp(\exp\sqrt L)$, bound the contribution below $W$ by $O(\sqrt L/\phi(d))$ and use Siegel--Walfisz above $W$, noting $d\le L^2\ll(\log W)^A$ for each fixed $A>0$. The error from partial summation is negligible uniformly, and $\log\log z=L-\log u$. These harmonic bounds are of the type in [@doyon2006 Lemmas 2.1--2.3]. Chebyshev's bound and partial summation give $$\sum_{d>T}\frac{\Lambda(d)}{d^2}\ll T^{-1},\
 \sum_{d>T}\frac{\Lambda(d)\log d}{d^2}\ll T^{-1}\log T,\
 \sum_{A<d\le B}\frac{\Lambda(d)}d\ll1+\log(B/A),$$ also $\sum_{d>T}\Lambda(d)(1+\log(d/T))/d^2\ll1/T$. For a prime power $d$, $\phi(d)\ge d/2$; for a product of $k$ coprime prime powers, the denominator is at least their product divided by $2^k$. The prime number theorem gives $$\sum_{d\le Y}\frac{\Lambda(d)}{\phi(d)}=\log Y+O(1),\qquad
 \sum_{p\le Y}\frac{(\log p)^2}{p-1}\sim\tfrac12(\log Y)^2 .$$

# Approximating the Carmichael overlap

For actual integers put $N_d(n)=\sum_{q\mid n,q\equiv1\bmod d}1$ and $$D_{\rm all}(n)=\sum_{d\ge2}\Lambda(d)(N_d(n)-1)_+
 =\log\frac{\prod_{q\mid n}(q-1)}{\operatorname{lcm}_{q\mid n}(q-1)} .$$ The usual prime-power formulas for the Carmichael function give $$0\le \log(n/\lambda(n))-D_{\rm all}(n)
 \le \log(n/\phi(n))+\sum_{q\mid n}(v_q(n)-1)\log q.$$ Indeed, each local Carmichael exponent is a multiple of $q-1$, and replacing the latter factors by the prime-power exponents increases the lcm by at most the product of the added prime powers. The prime-power factor 2 exception only reduces this increase. The right side has bounded mean, by summability of $\sum_q\log q\sum_{a\ge2}q^{-a}$ and $\sum_q-\log(1-1/q)/q$.

Restrict $D_{\rm all}$ to primes $\le z$, calling the result $D_z(n)$. Deleting $q>z$ costs at most $\sum_{d\mid q-1}\Lambda(d)\mathbf1[\exists r\ne q:r\mid n,\ r\equiv1\bmod d]$. For $d\le L$, ignore the indicator and use the harmonic tail bound. For $d>L$, use the pair bound $\Pr(qr\mid n)\le1/(qr)$ for distinct primes. Splitting at $\sqrt z$ gives $$\mathbb E(D_{\rm all}-D_z)\ll
 \log u\log L+L\log u\sum_{d>L}\frac{\Lambda(d)}{d^2}
 +L^2\sum_{d>\sqrt z}\frac{\Lambda(d)}{d^2}
 =o(\sqrt L\log L).$$ Thus all discarded terms are negligible in probability on the target scale, also for every fixed shifted integer.

For a single marginal, the classical Kubilius total-variation theorem, in the form stated by [@ford2022 Lemma 2.1], approximates the law of $(\mathbf1[q\mid n])_{q\le z}$ by the independent $B_q$, with error $O_\varepsilon(u^{-u}+x^{-1+\varepsilon})=o(1)$. We need no joint shifted version of the theorem. In the independent model let $A=\sum_{q\le z}F(q)B_q$ and $R=D-A$. Resampling $B_q$ changes $R$, if the indicator changes, by $\pm(W_q-F(q))$, where $W_q=\sum_{d\mid q-1}\Lambda(d)\mathbf1[\exists r\ne q:r\le z,\ r\equiv1\bmod d,\ B_r=1]$. The Efron--Stein inequality gives $$\operatorname{Var}R\le\sum_{q\le z}\frac{\mathbb E(W_q-F(q))^2}{q}.$$ Bound the square by three times the sum of squares of: missing terms $d\le Y$; terms $Y<d\le Z$, ignoring the occurrence restriction; and present terms $d>Z$. For small $d$, absence of another selected prime has probability $\le\exp(1-cL/Y)=\exp(1-c(\log L)^4)$, uniformly. The small contribution is this factor times $\sum_q F(q)^2/q\ll L(\log L)^2$ (shown below). Let $M=\sum_{Y<d\le Z}\Lambda(d)/d\ll\log\log L$. Middle terms with distinct base primes contribute $\ll LM^2$, using $H_z(de)\ll L/(de)$. For the same base prime $p$, write $e=p^a$ for the larger power; there are at most $a$ smaller powers, up to ordering. This contributes $\ll L\sum_{Y<e\le Z}a(\log p)^2/e\ll L\log Z\,M$. Both are $o(L(\log L)^2)$. For large powers $d\le e$, the joint probability of the two occurrences is at most $\min(H_z(d),H_z(e))\ll L/e$. Distinct base primes contribute $$\ll L^2\sum_{e>Z}\frac{\Lambda(e)}{e^2}
            \sum_{Z<d\le e}\frac{\Lambda(d)}d\ll L^2/Z.$$ Equal base primes contribute $\ll L^2\sum_{e=p^a>Z}a(\log p)^2/e^2\ll L^2\log Z/Z$. These too are negligible compared to $L(\log L)^2$. Hence $D-\mu_x=A-\mathbb EA+o_p(\sqrt L\log L)$. Marginal total variation transfers this identity to $D_z(n)$ and the corresponding actual additive sum; a finite union bound transfers it simultaneously to all fixed shifts.

# Exact variance and joint Gaussian limit

For each fixed $j\ge1$, $$\sum_{q\le z}\frac{F(q)^j}{q}\ll_j L(\log Y)^j.$$ Indeed, expand the $j$-th power and group the $j$ prime powers by common base. A group of size $h$ with maximum $p^a\le Y$ has at most $h a^{h-1}$ exponent assignments and contributes a factor at most $$\sum_{p^a\le Y}\frac{h a^{h-1}(\log p)^h}{\phi(p^a)}
 \ll_h(\log Y)^{h-1}\sum_{d\le Y}\Lambda(d)/\phi(d)\ll_h(\log Y)^h .$$ Use the harmonic bound for the combined lcm and sum over the finitely many partitions. Also $F(q)\le\log q$. Thus the $q^{-2}$ part of $V_x$ is bounded. The uniform harmonic asymptotic yields $$V_x\sim L\sum_{d,e\le Y}\frac{\Lambda(d)\Lambda(e)}{\phi(\operatorname{lcm}(d,e))}.$$ Distinct base primes contribute $(\log Y)^2+O(\log Y)$; the subtraction of same-base terms with product denominators is bounded by the convergent sum $\sum_p(\log p)^2(\sum_{a\ge1}1/\phi(p^a))^2$. Same-prime terms of maximal exponent 1 contribute $\tfrac12(\log Y)^2(1+o(1))$, and exponents at least 2 contribute $O(1)$ since $\sum_p\sum_{a\ge2}(2a-1)(\log p)^2/\phi(p^a)<\infty$. This gives the stated variance.

For the simultaneous shifts write $A_i=\sum_{q\le z}F(q)\mathbf1[q\mid n+h_i]$, and $a_x=\sum_{q\le z}F(q)/q$. In a residue model take $B_{q,i}=\mathbf1[R_q\equiv-h_i\bmod q]$, with independent primes. For different shifts the covariance of the sums is bounded: the covariance summand is $F(q)^2(1/q-1/q^2)$ for $q\mid h_i-h_j$ (finitely many fixed primes), and $-F(q)^2/q^2$ otherwise. For any fixed real $c_i$, the centered linear-combination increment $T_q=F(q)\sum_i c_i(B_{q,i}-1/q)$ has $\mathbb E|T_q|^j\ll_{j,c,t}F(q)^j/q$ for $j\ge2$. Consequently the normalized variance tends to $\sum_i c_i^2$, and for each fixed $j\ge3$, $$V_x^{-j/2}\sum_q\mathbb E|T_q|^j\ll L^{1-j/2}\longrightarrow0.$$ Independence across primes and the moment--cumulant identities give convergence of all normalized moments to the Gaussian moments: cumulants of order $j$ are bounded by a constant times the $j$-th absolute moment.

The actual shifted sums have the same limits of every fixed moment. Expand each centered product into uncentered monomials. Each degree-$j$ compatible set of divisibility conditions defines one residue class modulo a product of at most $j$ distinct primes; an incompatible set has probability zero in both models. The Chinese remainder theorem bounds the difference of the two probabilities by $1/\lfloor x\rfloor$. The total error in a degree-$j$ moment before normalization is $O_{j,c,t}(z^j(\log z)^j/x)=o(1)$. Gaussian moment determinacy and Cramér--Wold therefore yield the joint independent Gaussian limit for $(A_i-a_x)/\sqrt{V_x}$. The preceding approximations transfer this to the stated logarithmic Carmichael vector. The differences $\log((n+h_i)/(n+h_j))=o_p(1)$, so strict Carmichael orders converge to the reverse Gaussian orders, each of probability $1/t!$, and ties have density zero.

# Joint Euler ratios and nonuniformity

For fixed $P$, condition on any residue class modulo $\prod_{p\le P}p$. Remove those finitely many primes from the additive sums, changing their centered values by $O_P(1)$. The moment argument is unchanged with probability error $O_P(1/x)$; also all negligible-in-probability approximation errors remain so conditionally, since the conditioning class has fixed positive density. Thus the Gaussian limit is independent of every finite collection of prime residues. The log-tail contribution to Euler ratios from $p>P$ has expectation $O(\sum_{p>P}p^{-2})=O(1/P)$ both for actual integers and for the independent residue model. The latter products converge almost surely to positive values. First let $x\to\infty$, then $P\to\infty$; this gives the joint independence and convergence claimed.

There are no ties among $X_i$. For $p>\max|h_i-h_j|$, the log-ratio of a pair has independent increments equal to $\pm a_p$, where $a_p=-\log(1-1/p)>0$, each with probability $1/p$, otherwise zero. In a finite batch the number $K$ of active primes tends to infinity in probability as the batch grows, because its mean diverges and its variance is at most its mean. Conditional on the active set and all outside residues, the active signs are equiprobable. The subsets giving any one prescribed sum form an antichain since every $a_p>0$. By Sperner's theorem the conditional atom probability is at most $\binom K{\lfloor K/2\rfloor}2^{-K}=O((K+1)^{-1/2})$. Averaging and letting the batch grow proves the assertion. Actual $\phi$-orders agree asymptotically in distribution with the $X$-orders since the shifted $n+h_i$ have asymptotically equal scale. Independence proves the formula for $S_2$.

For $t=3$, take shifts $1,2,3$ and consider the probability that $X_2$ is the smallest. With probability $1/2$, the center is even and both neighbors odd. Among these residue cases, independently the center is divisible by 3 with probability $1/3$, giving center ratio $\le1/3$ and both neighbors' ratios $e^{-T}$; otherwise the center ratio is $\le1/2$, one neighbor has ratio $(2/3)e^{-T}$, the other $e^{-T}$. Each neighbor's $T=\sum_{p\ge5}a_p\mathbf1[R_p=r_p]$ has the same marginal law, even given the small-prime residues. Since $a_p\le1/(p-1)$, $$m=\mathbb ET\le\sum_{p\ge5}\frac1{p(p-1)}<.108,\quad
 v=\operatorname{Var}T\le\sum_{p\ge5}\frac1{p(p-1)^2}<.019,
 \quad \mathbb ET^2<.031 .$$ Exact rational bounds use the primes through 1000 and integer tails bounded by $1/1000$ and $1/(2\cdot999^2)$, respectively. Markov's inequality and the union bound give conditional failure probability of a strict center minimum (given center even) at most $$\tfrac23\cdot .031\left(\frac1{\log^2(4/3)}+\frac1{\log^2 2}+\frac1{\log^2 3}\right)<.312.$$ For the last inequality use the lower bounds $.287,.69,1.09$, respectively. Therefore the unconditional center-minimum probability exceeds $.344>1/3$. It would equal $1/3$ if all six permutations had equal probability. This proves the strict nonuniformity expected in [@doyon2006 Section 4].

Here is a short exact-arithmetic replay for the numerical inequalities.

    from fractions import Fraction as F
    from math import isqrt
    P=[p for p in range(5,1001)
       if all(p%d for d in range(2,isqrt(p)+1))]
    m=sum((F(1,p*(p-1)) for p in P),F(1,1000))
    v=sum((F(1,p*(p-1)**2) for p in P),
          F(1,2*999**2))
    assert m<F(108,1000) and v<F(19,1000)
    assert m*m+v<F(31,1000)
    r=[F(287,1000),F(69,100),F(109,100)]
    for a,low in zip([F(4,3),F(2),F(3)],r):
        w=(a-1)/(a+1)
        assert 2*sum(w**(2*j+1)/(2*j+1)
                     for j in range(3))>low
    assert F(2,3)*F(31,1000)*sum(1/t**2 for t in r)\
           <F(312,1000)

#### Scope and prior work.

The original existence results in [@doyon2006], the normal order of $\log(n/\lambda(n))$ proved in [@erdos1991], and the classical Kubilius and sieve estimates are credited. Normal order alone does not determine the centered fluctuations or their joint ordering. This result gives every ordering density and the simultaneous Euler-totient ordering law, not improved bounds for the first occurrence of a permutation.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; mathematical derivation and exact rational-arithmetic checks performed by its research agent. No Lean formalization or human verification claimed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root mathematical and primary-source audit passed, including harmonic bounds, Efron--Stein approximation, exact variance, joint moments, Euler-ratio independence and the strict nonuniformity bound. Current archive checks found no exact prior for these claims; not an absolute priority guarantee.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
