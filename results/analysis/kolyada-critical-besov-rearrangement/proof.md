# Failure of decreasing rearrangement at the critical Besov endpoint (2006/2007)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 31 December 2026.

## Abstract

We prove, in answer to Kolyada's question from 2006/2007, that a single positive continuous function on $[0,1]$ belongs to $B_{p,\infty}^{1+1/p}$ for every finite $p\ge1$, but its decreasing rearrangement belongs to none of these spaces. A staircase with disjoint height bands is constructed from dyadic sums of cubic spline steps. Its critical Besov seminorms stay finite, while rearrangement joins increasingly steep affine pieces to flat regions, producing unbounded critical difference quotients. 

## The historical endpoint

For $1\le p<\infty$, a measurable function $g$ on $[0,1]$, and a positive integer $k$, write

$$
\Delta_h^k g(x)=\sum_{i=0}^k(-1)^{k-i}\binom{k}{i}g(x+ih),\qquad
 \omega^k(g;t)_p=\sup_{0\le h\le t}\|\Delta_h^k g\|_{L^p([0,1-kh])},
$$

where $0\le t\le1/k$. For $\alpha>0$ the space $B_{p,\infty}^\alpha[0,1]$ consists of the $g\in L^p[0,1]$ with finite norm

$$
\|g\|_{B_{p,\infty}^\alpha}=\|g\|_p+
   \sup_{0<t\le1/k}t^{-\alpha}\omega^k(g;t)_p,
$$

where $k$ is the least integer strictly exceeding $\alpha$. Equivalently, the finite-difference bound $\|\Delta_h^k g\|_{L^p([0,1-kh])}\le C h^\alpha$ must hold for all $0<h\le1/k$, with a single $C<\infty$. Let $g^*$ denote the left-continuous decreasing rearrangement: for $0<s\le1$ it is

$$
\tag{1}
 g^*(s)=\inf\{y>0:\lambda_g(y)<s\},\qquad
 \lambda_g(y)=|\{x\in[0,1]: |g(x)|>y\}|.
$$

Here $|\cdot|$ on a set denotes Lebesgue measure. Its value at $s=0$ does not affect the norms.

Cianchi [2001](https://doi.org/10.1002/1522-2616%28200110%29230%3A1%3C19%3A%3AAID-MANA19%3E3.0.CO%3B2-D) proved boundedness of decreasing rearrangement on $B_{p,\theta}^\alpha[0,1]$ for $0<\alpha<1+1/p$. Kolyada [p. 49, following Theorem 4.2](https://dml.cz/bitstream/handle/10338.dmlcz/702492/NAFSA_106-2006-1_4.pdf#page=16) records the known failure when $1\le\theta<\infty$, $\alpha\ge1+1/p$, and when $\theta=\infty$, $\alpha>1+1/p$, and states:

> *"The case $\theta=\infty$, $\alpha=1+1/p$ is open."*
>
> [V. I. Kolyada, p. 49, 2007 proceedings](https://dml.cz/bitstream/handle/10338.dmlcz/702492/NAFSA_106-2006-1_4.pdf#page=16)

For the different map $g\mapsto|g|$, Oswald [Theorem 3(b)](https://dml.cz/bitstream/handle/10338.dmlcz/118471/CommentatMathUnivCarolRetro_33-1992-1_8.pdf#page=7) already exhibited a critical counterexample using a logarithmic cusp. Here the input is positive, and the loss of regularity is caused by decreasing rearrangement, not by absolute values. Kolyada's later work [Theorems 3.1, 4.1](https://arxiv.org/abs/2306.13938v1) on rearrangement estimates and limiting anisotropic embeddings concerns first moduli of continuity in higher dimensions and smoothness exponents below one. It is distinct from this endpoint.

**Theorem 1**. There exists a positive continuous $f:[0,1]\to\mathbb R$ such that, simultaneously for every finite $p\ge1$,

$$
f\in B_{p,\infty}^{1+1/p}[0,1],\qquad
 f^*\notin B_{p,\infty}^{1+1/p}[0,1].
$$

*Proof.* The two relevant orders of difference are $k=2$ if $p>1$ and $k=3$ if $p=1$. We first build a step whose difference norm is concentrated near its transition scale. Adding such steps at dyadic scales allows a large slope without a large critical norm.

*A spline step and its estimates.* Set $Q(x)=(\max\{x,0\})^3$ and

$$
\begin{gathered}
 S(x)=\tfrac16\bigl(Q(x+3)-2Q(x+2)+Q(x+1)\\
                 -Q(x-1)+2Q(x-2)-Q(x-3)\bigr).
\end{gathered}
$$

Expanding the cubics gives $S(x)=0$ for $x\le-3$, $S(x)=4$ for $x\ge3$, and $S(x)=x+2$ on $[-1,1]$. Also $S(-x)=4-S(x)$, using $Q(x)-Q(-x)=x^3$. For $-3\le x\le-2$ we have $S(x)=(x+3)^3/6$, and for $-2\le x\le-1$, $S(x)=((x+3)^3-2(x+2)^3)/6$. On the latter interval put $z=x+2\in[0,1]$; the numerator $(1+z)^3-2z^3$ lies in $[0,8]$ since $1+z\ge2z$. Thus $0\le S\le4$ by symmetry, and $S(x)\le4/3$ for $x\le-1$. In particular $S(x)<2$ for $x<0$ and $S(x)>2$ for $x>0$. These facts yield, for $0\le t\le1/2$,

$$
\tag{2}
 S(x)<2-t\quad(x<-t),\qquad S(x)\ge2-t\quad(x\ge-t).
$$

Indeed outside the linear interval use the bound $4/3<3/2$ on the left and symmetry on the right, and inside it use $S=x+2$.

We also have

$$
\tag{3}
 |\Delta_h^k S(x)|\le100\min(1,h^k),\qquad h>0,\quad k=2,3.
$$

To see this directly, for $0<h\le1$ and $x\le6$ we claim $|\Delta_h^2Q(x)|\le42h^2$. If $x\ge0$, the difference equals $6(x+h)h^2$. If $x<0\le x+h$, it equals $6(x+h)h^2-x^3$, with $x+h\le h$ and $-x\le h$. If $x+h<0\le x+2h$, it is at most $h^3$; otherwise it is zero. For the third difference and all $h>0$, the corresponding cases give the bound $8h^3$: if $x\ge0$ it equals $6h^3$; if $x<0\le x+h$ it equals $6h^3+x^3$; if $x+h<0\le x+2h$ it equals $(z+h)^3-3z^3$ for $z=x+2h\in[0,h]$; if $x+2h<0\le x+3h$ it is at most $h^3$; otherwise it is zero. Apply these bounds to the six translates of $Q$ in $S$. For the second difference with $x>3$ all terms in the difference of $S$ are equal-tail values, so it vanishes. For $x\le3$, each shifted argument is $\le6$. The coefficients have total absolute sum $8/6$, proving the small-step estimate in (3). For $h>1$ use $0\le S\le4$ and the binomial coefficients.

For $a\ge0$, $r>0$ and $c\in\mathbb R$, let $T_{a,r,c}(x)=ar S((x-c)/r)$. Its $k$th difference vanishes outside $[c-3r-kh,c+3r]$, an interval of length at most $9\max(r,h)$. Scaling (3) and taking the $L^p$ norm on the whole line gives, for $\beta=k-1-1/p>0$,

$$
\tag{4}
 \|\Delta_h^k T_{a,r,c}\|_{L^p(\mathbb R)}\le
 900a h^{1+1/p}\min\{r/h,(h/r)^\beta\}.
$$

Indeed for $h\le r$ the bound is $100ar(h/r)^k(9r)^{1/p}$, and for $h\ge r$ it is $100ar(9h)^{1/p}$; use $9^{1/p}\le9$. Both choices of $k$ above give $\beta>0$.

For every $h,r>0$ and integer $m\ge1$,

$$
\tag{5}
 \sum_{i=0}^{m-1}\min\left\{\frac{r2^{-i}}h,
                    \left(\frac h{r2^{-i}}\right)^\beta\right\}
 \le C_\beta:=\frac1{1-2^{-\beta}}+2.
$$

Choose the smallest integer $N\ge0$ for which $r2^{-N}\le h$. For $i=N+l$ with $l\ge0$, the summand is at most $2^{-l}$. When $N>0$, for $i=N-1-l\ge0$ the summand is at most $2^{-l\beta}$, because $r2^{-(N-1)}>h$. Sum the two geometric series, or any finite portions of them. The bound is independent of the number of scales, the crucial property for the construction.

*A staircase made of dyadic connectors.* For $j=0,1,\ldots$ set

$$
a_j=2^{-j},\qquad r_j=2^{-j}/64,\qquad N_j=4^j,
 \qquad s_j=\tfrac34(1-2^{-j}).
$$

Then $s_{j+1}=s_j+24r_j$; the consecutive blocks $[s_j,s_{j+1}]$ accumulate at $3/4$. Put $c_j=s_j+3r_j$, $u_j=s_j+9r_j$, $v_j=s_j+18r_j$, and define the scales $\rho_{ji}=r_j2^{-i}$ for $0\le i<N_j$. The cumulative drop and bump coefficient are

$$
D_j=4a_j\sum_{i<N_j}\rho_{ji},\qquad
 b_j=\frac{a_j}{2r_j}\sum_{i<N_j}\rho_{ji}.
$$

In particular $D_j>0$, $D_j\le a_j/8$, $0<b_j\le a_j$, and $4b_jr_j=D_j/2$. Define

$$
\begin{aligned}
 C_j(x)&=\sum_{i<N_j}T_{a_j,\rho_{ji},c_j}(x),\\
 B_j(x)&=T_{b_j,r_j,u_j}(x)-T_{b_j,r_j,v_j}(x),\\
 f(x)&=2-\sum_{j\ge0}(C_j(x)-B_j(x)).
 \end{aligned}
$$

The connector $C_j$ is zero for $x\le s_j$ and equals $D_j$ for $x\ge s_j+6r_j$, with $0\le C_j\le D_j$ everywhere. The bump lies in $[0,D_j/2]$: its first step finishes before the second begins, and both steps have range $[0,D_j/2]$. It is zero outside $[s_j+6r_j,s_j+21r_j]$ and equals $D_j/2$ on $[s_j+12r_j,s_j+15r_j]$. Hence $0\le C_j-B_j\le D_j$ and each loss equals zero before its block and $D_j$ after its block. Since $\sum_{j\ge0}D_j\le(1/8)\sum_{j\ge0}2^{-j}=1/4$, the series defining $f$ converges uniformly on $\mathbb R$ to a continuous function with $7/4\le f\le2$. Restrict it to $[0,1]$. On the $j$th block set

$$
H_j=2-\sum_{l<j}D_l,\qquad H_{j+1}=H_j-D_j,\qquad
 M_j=H_j-D_j/2.
$$

Then $f=H_j-C_j+B_j$ there, with values in $[H_{j+1},H_j]$. The connector comes first, descending through the middle height $M_j$; the subsequent bump reaches exactly this height on an interval of length $3r_j$.

*The input belongs to every critical space.* Fix finite $p\ge1$, let $k$ be its appropriate order and $\beta=k-1-1/p$. Equations (4) and (5) bound $\|\Delta_h^k C_j\|_{L^p(\mathbb R)}$ by $900a_j C_\beta h^{1+1/p}$. The two bump steps are each bounded by $900b_j h^{1+1/p}$, since the minimum in (4) is at most one. For each partial sum of $f$, the constant term has zero difference, so Minkowski's inequality bounds the norm of its difference by $1800(C_\beta+2)h^{1+1/p}$, using $b_j\le a_j$ and $\sum a_j=2$. Fatou's lemma passes this bound to the pointwise limit of the finite differences. Restriction then gives

$$
\|\Delta_h^k f\|_{L^p([0,1-kh])}
 \le1800(C_\beta+2)h^{1+1/p},\qquad 0<h\le1/k.
$$

The $L^p[0,1]$ norm of $f$ is finite by boundedness. This proves the input membership for every $p$, with the same function $f$ independent of $p$.

*The rearranged affine pieces and plateaux.* Define $A_j=a_jN_j=2^j$ and $\varepsilon_j=r_j2^{-(N_j+1)}$. For $0\le\delta\le\varepsilon_j$ all scales satisfy $0\le\delta/\rho_{ji}\le1/2$. Applying (2) to each step in $C_j$ shows that

$$
C_j(x)<D_j/2-A_j\delta\quad\Longleftrightarrow\quad x<c_j-\delta,
$$

since the threshold sum is $\sum_{i<N_j}a_j\rho_{ji}(2-\delta/\rho_{ji})=D_j/2-A_j\delta$. The latter sum is positive, and $c_j-\delta$ is strictly inside the connector region. For $x\le s_j+6r_j$ within the $j$th block we have $B_j=0$; for the subsequent part of the block $f\le M_j$. All preceding blocks have values at least $H_j$, and later blocks have values at most $H_{j+1}$. These facts give the exact superlevel set, including the constant parts of $f$ outside the blocks:

$$
\tag{6}
 f(x)>M_j+A_j\delta\quad\Longleftrightarrow\quad x<c_j-\delta.
$$

Since $0<c_j-\delta<1$, its measure within $[0,1]$ is $c_j-\delta$. For every $y<M_j$, the superlevel measure is at least $c_j+3r_j$, because it includes the whole initial segment $[0,c_j)$ and the disjoint bump plateau $[s_j+12r_j,s_j+15r_j]$.

Using the exact distribution-infimum convention (1), we obtain

$$
\tag{7}
 \begin{aligned}
 f^*(c_j-\delta)&=M_j+A_j\delta,&0\le\delta<\varepsilon_j,\\
 f^*(s)&=M_j,&c_j\le s<c_j+3r_j.
 \end{aligned}
$$

For the first identity any level below $M_j+A_j\delta$ has measure at least $c_j-\delta$ by monotonicity of the distribution; levels slightly above it have strictly smaller measure by (6), taking $\delta'>\delta$ tending down to $\delta$. For the second identity, any level below $M_j$ has measure at least $c_j+3r_j$, whereas every level above $M_j$ has measure less than $c_j$ by (6) and monotonicity. This proves the two infima, even at their common endpoint $s=c_j$.

For completeness, (1) gives a genuine measurable nonincreasing rearrangement of $f$. If $s>\lambda_f(y)$ then $f^*(s)\le y$. If $0<s<\lambda_f(y)$, continuity of measure from below applied to $\{f>y+2^{-n}\}\uparrow\{f>y\}$ yields some $y'>y$ with $s<\lambda_f(y')$, so $f^*(s)\ge y'>y$. The strict superlevel of $f^*$ on $[0,1]$ is therefore squeezed between $(0,\lambda_f(y))$ and $[0,\lambda_f(y)]$, with equal measure, for every $y>0$. This recovers equimeasurability.

*Divergence of the critical differences.* Put $h_j=\varepsilon_j/2$ and let $x$ range over $I_j=[c_j-3h_j/4,c_j-h_j/2]$. This is an interval of length $h_j/4$ within $[0,1-kh_j]$ for either $k=2,3$: $c_j\ge3r_j$, $h_j\le r_j/4$ and $c_j+3h_j<c_j+3r_j<1$. By (7), the first sample is $f^*(x)=M_j+A_j(c_j-x)$; the remaining samples $f^*(x+ih_j)$ for $1\le i\le k$ all equal $M_j$. Consequently $|\Delta_{h_j}^k f^*(x)|=A_j(c_j-x)\ge A_j h_j/2$ throughout $I_j$. It follows that

$$
\begin{aligned}
 \|\Delta_{h_j}^k f^*\|_{L^p([0,1-kh_j])}
 &\ge\tfrac12 A_j h_j(h_j/4)^{1/p},\\
 h_j^{-1-1/p}\|\Delta_{h_j}^k f^*\|_{L^p([0,1-kh_j])}
 &\ge\tfrac12 A_j4^{-1/p}\longrightarrow\infty,
 \end{aligned}
$$

as $j\to\infty$ since $A_j=2^j$. This proves nonmembership for all finite $p\ge1$ and thus refutes even preservation of the critical space, not merely a uniform operator bound. □

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/28fbfceec078d5594770b4174a051c7e127c56c7/results/analysis/kolyada-critical-besov-rearrangement/lean) verifies the complete theorem for one actual continuous witness and all real $p\ge1$, using Lebesgue integrals and the source's forward differences, modulus and rearrangement. It proves all spline, norm and distribution estimates, including equimeasurability, with no external theorem premises. Earlier formalizations of classical equimeasurability are credited in the [code documentation](lean/README.md).

## AI Usage

OpenAI Dot developed the original staircase argument and then the cubic-spline proof with its Lean formalization.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof and all fifteen formal modules, which were independently replayed. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/kolyada-critical-besov-rearrangement/note.pdf) used clipped logarithmic derivatives, sine-squared bumps and a one-sided derivative comparison after rearrangement. This revision uses dyadic cubic spline steps, flat-topped bumps and exact finite differences of the rearrangement, matching the fully formalized alternative. The theorem and its scope are unchanged.

## References

- Andrea Cianchi. Rearrangements of functions in Besov spaces. *Mathematische Nachrichten* 230(1):19–35, 2001. [DOI](https://doi.org/10.1002/1522-2616%28200110%29230%3A1%3C19%3A%3AAID-MANA19%3E3.0.CO%3B2-D).
- Viktor I. Kolyada. [On embedding theorems](https://dml.cz/handle/10338.dmlcz/702492). In Jiří Rákosník, ed., *Nonlinear Analysis, Function Spaces and Applications*, vol. 8, pp. 35–94. Institute of Mathematics, Academy of Sciences of the Czech Republic, 2007.
- Viktor I. Kolyada. Rearrangement estimates and limiting embeddings for anisotropic Besov spaces. *Analysis Mathematica* 49(4):1053–1071, 2023. [DOI](https://doi.org/10.1007/s10476-023-0241-3), [arXiv:2306.13938v1](https://arxiv.org/abs/2306.13938v1).
- Patrick Oswald. [On the boundedness of the mapping $f\to |f|$ in Besov spaces](https://dml.cz/handle/10338.dmlcz/118471). *Commentationes Mathematicae Universitatis Carolinae* 33(1):57–66, 1992.
