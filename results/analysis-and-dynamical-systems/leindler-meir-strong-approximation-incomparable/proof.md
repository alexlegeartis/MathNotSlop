# Incomparable strong Fourier approximation classes (1984–1991)

## Question

For continuous $2\pi$-periodic functions let $s_nf$ be the $n$th Fourier partial sum and $\tau_nf=n^{-1}\sum_{k=n+1}^{2n}s_kf$ for $n\ge1$. Leindler and Meir (Leindler and Meir 1984), p. 372, define the classes by $$S_p(\lambda)=\{f:\sup_x\sum_{n\ge0}\lambda_n|s_nf(x)-f(x)|^p<\infty\},$$ with $V_p(\lambda)$ defined by the analogous error of $\tau_n$. Positive monotone weights satisfying $\lambda_n/\lambda_{2n}\le K$ give $S_p(\lambda)\subset V_p(\lambda)$ for $p\ge1$. They leave open this inclusion for $0<p<1$. Leindler (Leindler 1991), p. 68, explicitly conjectures:

> neither $S_p(\lambda)\subset V_p(\lambda)$ nor $V_p(\lambda)\subset S_p(\lambda)$ hold generally.

<div class="theorem">

**Theorem 1**. *For each $0<p<1$ both non-inclusions hold already with $\lambda_n=1$. For each $p>0$, $V_p(1)\not\subset S_p(1)$. In all cases the counterexamples have absolutely convergent Fourier series.*

</div>

## Localized modulated packets

For integer $m\ge2$ put $$g_m(x)=\left|\frac1m\sum_{k=0}^{m-1}e^{ikx}\right|^2,\quad
g_m=\sum_{|k|<m}d_{m,k}e^{ikx},\quad d_{m,k}=\frac{m-|k|}{m^2}.$$ The nonnegative symmetric coefficients sum to one and have first moment zero. Write $u=\operatorname{dist}(x,2\pi\mathbb Z)$ and $h(t)=\min(t,t^{-2})$ for $t>0$, $h(0)=0$. The sine quotient for $g_m$ and its derivative give $$|g_m(x)|\le C\min(1,(mu)^{-2}),\quad |g_m'(x)|\le Cm\min(1,(mu)^{-2}).$$ For $mu\le1$ use the coefficient sums; otherwise use $|\sin(x/2)|\ge u/\pi$ and differentiate the quotient, giving terms bounded by $C/(mu^2)+C/(m^2u^3)$.

For $N\ge100m$, $r=1,2$, define real packets $$P^{(r)}_{N,m,a}(x)=a g_m(x)\operatorname{Re}\{e^{iNx}(1-e^{4imx})^r\}.$$ The positive cosine frequencies lie in $r+1$ disjoint blocks centered at $N+4lm$, $0\le l\le r$, each radius $m-1$, with total absolute coefficient sum at most $2^r a$. Both packets vanish at zero. Since $|1-e^{4imx}|\le C\min(1,mu)$, $$|P^{(r)}(x)|\le Ca h(mu). \tag{1}$$ For $P^{(2)}=\sum A_k\cos(kx)$ define the frequency moment $$Q(x)=\sum(k-N)A_k\cos(kx)
=a\operatorname{Re}\left[\frac{e^{iNx}}i\frac{d}{dx}
\{g_m(x)(1-e^{4imx})^2\}\right].$$ The preceding derivative bound and double zero factor give $|Q(x)|\le Camh(mu)$, and $Q(0)=0$.

Given positive ratios $r_j\le 10^{-3}$, choose increasing integers $N_j,m_j$ with $m_j=\lfloor r_jN_j\rfloor\ge2$, $m_j/N_j\in[r_j/2,r_j]$, $m_{j+1}\ge2m_j$ and $N_{j+1}\ge10N_j$. Put $a_j=N_j^{-1/p}$; these are summable and all bands are disjoint. For any $p>0$, $$\sup_{u\in[0,\pi]}\sum_j h(m_ju)^p<\infty, \tag{2}$$ by summing geometric series below and above $m_ju=1$.

## First non-inclusion

Let $0<p<1$ and take $r_j=10^{-3}j^{-\alpha}$ where $1<\alpha<1/p$, so $\sum r_j<\infty$ but $\sum r_j^p=\infty$. Put $F_j=P^{(1)}_{N_j,m_j,a_j}$ and $f=\sum F_j$. For $n$ below the first frequency the partial-sum error is $-F_j$, above the last it is zero, and in $O(m_j)$ intermediate positions the absolute error is at most $2a_j$. By (1), $$\sum_n |s_nF_j(x)-F_j(x)|^p
\le C_p[N_ja_j^ph(m_ju)^p+m_ja_j^p]
\le C_p[h(m_ju)^p+r_j].$$ Subadditivity of the $p$th power, uniform convergence, Fatou’s lemma and (2) give $f\in S_p(1)$.

For $3N_j/5\le n\le4N_j/5$, the whole packet is within $[n+2,2n]$ and all earlier/later packets are fully included/excluded. At $x=0$ the other packets contribute zero. In that frequency range the multiplier of $\tau_n$ is $(2n-k+1)/n$. The two block coefficient sums are $a_j,-a_j$, and their total frequency moment is $-4a_jm_j$. Therefore $\tau_nf(0)-f(0)=4a_jm_j/n$. These disjoint ranges have at least $cN_j$ integers each, contributing at least $c_p r_j^p$ in total for packet $j$. Summing gives divergence, so $f\notin V_p(1)$.

## Reverse non-inclusion

Now $p>0$ is arbitrary. Take $r_j=10^{-3}/j$, $G_j=P^{(2)}_{N_j,m_j,a_j}$ and $g=\sum G_j$. The gap after the first frequency block and before the second has at least $m_j$ indices $n$. At zero, the partial-sum error is $a_j$ there; all other packets contribute zero. Thus its sum of $p$th powers is at least $\sum m_ja_j^p\ge\frac12\sum r_j=\infty$.

For each packet suppress subscripts and let $[L,U]=[N-m,N+9m]$ contain all frequencies. If $2n<L$, $\tau_nG-G=-G$; if $n+1\ge U$, the error is zero. If $n+1<L$ and $2n\ge U$, the whole band lies in the linear multiplier range, giving $$\tau_nG-G=\frac{n+1-N}{n}G-\frac1n Q.$$ Here $n\asymp N$, and (1) and the bound on $Q$ imply error at most $Ca h(mu)$. All remaining indices lie in two ranges $L\le2n<U$ or $L\le n+1<U$, each containing $O(m)$ indices. In the first case all nonzero multipliers are $O(m/N)$, and in the second case the error multipliers are $O(m/N)$; by the coefficient sum, both errors are bounded by $|G|+Ca m/N$. Consequently $$\sum_n|\tau_nG_j(x)-G_j(x)|^p
\le C_p[N_ja_j^ph(m_ju)^p+m_j(a_jm_j/N_j)^p]
\le C_p[h(m_ju)^p+r_j^{p+1}].$$ For $p\le1$ sum by subadditivity and use (2). For $p\ge1$ apply Minkowski in the $n$ index to the finite packet sums and pass to the limit by Fatou: $$\bigg(\sum_n|\tau_ng(x)-g(x)|^p\bigg)^{1/p}
\le C_p\sum_j [h(m_ju)+r_j^{1+1/p}].$$ This is uniformly bounded by (2) with exponent one and convergence of the last sum. Thus $g\in V_p(1)$ but $g\notin S_p(1)$.

## Related work and scope

Németh (Németh 1985) concerns the separate Fejér-mean class and gives different non-inclusions. Leindler’s 1991 stronger class takes the power before averaging, whereas our theorem concerns the stated original $V_p(\lambda)$. No direct later solution was located in targeted searches. The weight choice is admissible and settles the general conjecture, not failure for every possible weight sequence. The two historical clauses are grouped in one proof note.

## AI Usage

OpenAI Dot constructed first- and second-difference modulated Fejér packets and proved the bounds, checking the original papers and adjacent literature.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the source statements, Fourier multipliers, moment cancellations, uniform summability and divergence. No human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-lei" class="csl-entry">

Leindler, László. 1991. “Embedding Results Pertaining to Strong Approximation.” *Acta Scientiarum Mathematicarum (Szeged)* 55: 67–73.

</div>

<div id="ref-lm" class="csl-entry">

Leindler, László, and Amram Meir. 1984. “Embedding Theorems and Strong Approximation.” *Acta Scientiarum Mathematicarum (Szeged)* 47: 371–75.

</div>

<div id="ref-nemeth" class="csl-entry">

Németh, J. 1985. “Embedding Theorems and Strong Approximation.” *Acta Scientiarum Mathematicarum (Szeged)* 48: 375–78.

</div>

</div>
