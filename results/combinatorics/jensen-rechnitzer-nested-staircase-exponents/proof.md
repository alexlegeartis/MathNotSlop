# Critical exponents of nested staircase polygons (2008)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 31 December 2026.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 1664.

## Abstract

We prove the conjectured leading critical exponent for every fixed positive nesting depth in the rotated staircase polygon model of Jensen and Rechnitzer (2008), with explicit amplitude and coefficient asymptotic. The sum over all depths has sharp two-sided radial singular growth $t^{-2}(\log(1/t))^{-6}$, where $t=1-4z$. We do not determine an exact leading constant or coefficient asymptotic for this sum, or the full indicial spectrum of the fixed-depth generating functions.

Jensen and Rechnitzer [2] count staircase polygons with nested punctures, where successively nested polygons are rotated by $90^\circ$ and each outer polygon avoids the minimum bounding rectangle of the configuration inside it. Let $P_k(z)$ be their generating function for depth $k$, with $z$ marking total half-perimeter and $P_0$ counting ordinary staircase polygons. Their exact wrapping operator, [2, Eqs. (16), (18)--(19)], constructs $P_k$ from $P_{k-1}$. They checked the leading exponent for $k\le10$ and posed the following questions.

> Does the leading singular exponent at $z=1/4$ equal $-2+2^{1-k}$ for every fixed $k\ge1$? What is the behavior of $\sum_{k\ge0}P_k(z)$ near its critical point? [Jensen and Rechnitzer (2008), §7, p. 13](https://arxiv.org/pdf/cond-mat/0610605v2#page=13) [2] (paraphrased).

These nesting questions occur in the 2008 version, not Jensen's [2006 single-puncture preprint](https://arxiv.org/abs/cond-mat/0610605v1). The nested rotated model differs from ordinary punctured polygons studied by Richard, Jensen and Guttmann [3].

## Keeping the inner perimeter marker fixed

A bivariate generating function alone does not distinguish the perimeter of the outer polygon from those of its nested punctures. Let $H_k(x,y;z)$ count the outer horizontal and vertical half-perimeters by $x,y$ and the sum of all deeper half-perimeters by $z$. The total-perimeter generating function is $P_k(z)=H_k(z,z;z)$. The unpunctured function $H_0(x,y;z)=P(x,y)$ is independent of $z$, with

$$
P(x,y)=\frac{1-x-y-\sqrt{(1-x-y)^2-4xy}}2.
$$

Write $\sigma$ for the source kernel root in [2, Eq. (16)]. In Eq. (18) of that paper the variables marking the outer width and height of the inner configuration are replaced, while the marker of all already nested perimeters must remain fixed. More explicitly, Eq. (18) and the four facts preceding it give

$$
H_{k+1}(x,y;z)=B(x,y)
 H_k\left(\frac{xz}{(1-\sigma y)^2},\sigma^2yz;z\right),
$$

where

$$
B(x,y)=\left(\frac{\sigma^2 y}{1-\sigma^2 y}\right)^2
                  \frac{x^2}{(1-\sigma y)^2}.
$$

This is the original wrapping operator with its suppressed third argument made explicit: the factors of $z$ in the first two arguments count the perimeter of the new inner outermost polygon, and the third argument counts its own punctures. In particular $z$ is not replaced when the operator is iterated.

On the diagonal $x=y=u$, put

$$
d=\sqrt{1-4u},\qquad g(d)=\frac{(1-d)^2}{4},
 \qquad b(d)=\frac{g(d)^2}{d^2}.
$$

Then $\sigma=2/(1+d)$, $P(u,u)=g(d)$, $B(u,u)=b(d)$, and both transformed arguments equal $z(1-d)/(1+d)$. Define

$$
t=1-4z,\quad u_0=z,\quad
 u_{j+1}=z\frac{1-d_j}{1+d_j},\quad d_j=\sqrt{1-4u_j}.
$$

For $0<t<1$ we therefore obtain

$$
d_0=\sqrt t,\qquad
 d_{j+1}^2=\frac{2d_j+t(1-d_j)}{1+d_j}.                   \tag{1}
$$

Here $0<d_j<d_{j+1}<1$, since $d_{j+1}^2-d_j^2=(1-d_j)[d_j(d_j+2)+t]/(1+d_j)>0.$ For $F_k(t)=P_k((1-t)/4)$, the exact product becomes

$$
F_k(t)=g(d_k)\prod_{j<k}b(d_j).
$$

One can check the marker convention at the lowest degree. The inner bounding rectangle lies strictly inside the enclosing polygon, so the enclosing lattice bounding rectangle extends at least one unit beyond each of its four sides. The minimum widths and heights at consecutive levels are therefore at least $1,3,\ldots,2k+1$, starting at the innermost level. Concentric lattice squares of these sizes are allowed rotated staircase polygons and attain this minimum, giving total half-perimeter $2\sum_{j=0}^k(2j+1)=2(k+1)^2$ (in particular $2+6+10=18$ at depth two). The recurrence indeed has $u_j\sim z^{j+1}$ as $z\downarrow0$, with $P(u,u)\sim u^2$ and $B(u,u)\sim u^4$. Thus $P_k(z)\sim z^{2(k+1)^2}$ at zero, including $z^{18}$ for $k=2$. Replacing the fixed $z$ by the current $u_j$ would instead give $z^{20}$ at depth two.

We next isolate an exact telescoping factor. For $\sqrt t\le s<1$, let

$$
\lambda_t(s)=\frac{2+t(1-s)/s}{1+s},\qquad
 W_t(s)=\frac{g(s)^2}{\lambda_t(s)^2}.
$$

By (1), $d_{j+1}^2=d_j\lambda_t(d_j)$ and $t\le d_j^2$. Thus

$$
\frac{2}{1+s}\le\lambda_t(s)\le2,\qquad
 b(d_j)=W_t(d_j)\frac{d_{j+1}^4}{d_j^4}.
$$

We obtain the useful identity

$$
F_k(t)t^2=g(d_k)d_k^4\prod_{j<k}W_t(d_j).                \tag{2}
$$

Here and below empty products are one.

**Theorem 1.**

For every fixed integer $k\ge1$, as $z\uparrow1/4$ and $t=1-4z$,

$$
P_k(z)\sim A_k t^{-\alpha_k},\qquad
 \alpha_k=2-2^{1-k},\qquad A_k=2^{2-6k-2^{2-k}}.
$$

The radius of convergence is $1/4$, and

$$
[z^n]P_k(z)\sim\frac{A_k}{\Gamma(\alpha_k)}4^n n^{\alpha_k-1}.
$$

*Proof.* For each fixed $j$, $d_j\to0$ as $t\downarrow0$. Since $t/d_j\le d_j$, (1) gives $d_{j+1}^2\sim2d_j$, hence

$$
d_j^2\sim C_j t^{2^{-j}},\qquad C_0=1,\quad
 C_{j+1}=2\sqrt{C_j},\quad C_j=2^{2-2^{1-j}}.
$$

Since $g(d_j)\to1/4$ and $W_t(d_j)\to1/64$ for fixed $j$ (because $t/d_j\le d_j\to0$), (2) gives

$$
F_k(t)t^2\sim \tfrac14 C_k^2\,64^{-k}t^{2^{1-k}},
$$

which proves the stated real asymptotic, including the amplitude.

To pass to coefficients, verify the complex singularity hypotheses of transfer. Put $R=1/4$. For $|z|\le R$, $z\ne R$, each $u_j(z)$ in the above recursion lies in $|u_j|<R$ except possibly $u_0=z$. Indeed, if $|u|\le R$ and $u\ne R$, then $s=\sqrt{1-4u}$ on the principal branch has $\Re s>0$, so

$$
\left|z\frac{1-s}{1+s}\right|<R.
$$

Both the argument map and the prefactor $g(s)^2/s^2$ are analytic near each such point. Induction shows analyticity of the nested expression across the rest of the critical circle and in the open disk. Its Taylor germ is the source generating function. Radial divergence at $R$ therefore proves the radius is exactly $R$ for $k\ge1$.

For a fixed $k\ge1$, put $q=2^{k+1}$ and $w=t^{1/q}$. In a slit neighborhood of $R$ take the branch positive on the incoming interval. In (1), $t=w^q$ and $d_0=w^{2^k}$. Inductively each $d_j$ for $0\le j\le k$ is $w^{2^{k-j}}$ times an analytic factor with positive constant term: in

$$
d_{j+1}^2=d_j\frac{2+(t/d_j)(1-d_j)}{1+d_j}
$$

the quotient $t/d_j$ is analytic and vanishes at zero. Thus $F_k=w^{-m}A(w)$, where $A$ is analytic and $m=2\sum_{j<k}2^{k-j}=2q-4>0.$ The real limit gives $A(0)=A_k$ and $m/q=\alpha_k$. This local expression agrees with the function in the open disk by the identity theorem, and the boundary neighborhoods at every other point can be glued to it to obtain a dented domain. There

$$
P_k(z)=A_k(1-z/R)^{-\alpha_k}
          +O((1-z/R)^{-\alpha_k+1/q}).
$$

The single-singularity transfer theorem [1, Theorems VI.1, VI.3 and VI.4] gives the claimed coefficient equivalent. □

**Theorem 2.**

The sum $Q(z)=\sum_{k\ge0}P_k(z)$ converges on $0\le z<1/4$, defines a generating series of radius $1/4$, and has sharp two-sided growth

$$
Q(z)\asymp t^{-2}(\log(1/t))^{-6}
 \qquad(z\uparrow1/4).
$$

The implied constants are positive and independent of $z$.

*Proof.* We estimate the depth at which the iterates $d_j$ leave a small neighborhood of zero. For $0<t<1/256$ let $N$ be the first index with $d_N\ge1/16$. Since $d_{j+1}^2\ge2d_j/(1+d_j)$ by (1), we have $d_{j+1}>5d_j$ before this threshold. Thus $N$ exists, $d_N\le\sqrt{1/8}<3/8$, and

$$
\sum_{j<N}d_j\le d_N/4.
$$

The normalized factors in (2) satisfy

$$
1-4s\le (1-s)^4\le64W_t(s)
       \le(1-s)^4(1+s)^2\le1
       \qquad(\sqrt t\le s<1).
$$

The bounds follow from the preceding bounds on $\lambda_t$, Bernoulli's inequality, and $(1-s)^2(1+s)\le1$. For the pre-threshold factors, multiplication and the bound on their sum therefore give

$$
\tfrac12\le\prod_{j<N}64W_t(d_j)\le1.                     \tag{3}
$$

Also

$$
F_{k+1}(t)t^2=g(d_{k+1})g(d_k)^2d_k^2\prod_{j<k}W_t(d_j), \tag{4}
$$

by (2) and the recurrence. At $k=N$, $1/16\le d_N<3/8$, and the right side of (1) is increasing in $d_j$, so

$$
d_{N+1}^2\le\frac{3/4+1/256}{1+3/8}< (4/5)^2.
$$

The factors outside the product are bounded above and below by positive constants; hence (3)--(4) give

$$
F_{N+1}(t)\asymp t^{-2}64^{-N}.                           \tag{5}
$$

The threshold is logarithmic on the scale $L=\log(1/t)$. From $\sqrt{d_j}\le d_{j+1}\le\sqrt{2d_j}$, induction yields

$$
t^{2^{-(j+1)}}\le d_j\le2t^{2^{-(j+1)}}.
$$

In particular $1/16\le d_N<3/8$ entails

$$
2^{N+1}\log(8/3)\le L\le2^{N+1}\log32.
$$

It follows that $64^N\asymp L^6$. Equation (5) supplies the desired lower bound for $Q$.

For the sum before the threshold, $d_j\le d_{j+1}^2$ implies $d_k\le d_N^{2^{N-k}}\le(1/2)^{2^{N-k}}$ for $0\le k\le N$. Using (4) with $g\le1/4$ and $W_t\le1/64$, and writing $h=N-k$,

$$
F_{k+1}(t)t^2 64^N\le2^{6h-2\cdot2^h}
                     \le2^{16-h}.
$$

The last inequality is the elementary bound $7h\le 2\cdot2^h+16$ for integers $h\ge0$ (check $h\le3$, then use induction). Summation gives a constant upper bound on the scaled prefix.

Finally by (1), $d_{N+1}\ge\sqrt{2/17}>1/3$. For $d_j\ge1/3$, we have $b(d_j)\le1/9<1/2$; moreover

$$
F_{j+1}(t)\le b(d_j)F_j(t)
$$

since $g$ decreases as the $d_j$ increase. The tail beyond depth $N+1$ is at most a constant times (5). The depth-zero term is bounded. This proves the matching upper bound and convergence for all sufficiently small $t>0$.

Every $P_k$ has nonnegative integer coefficients. The convergence of their sum thus also holds for all smaller nonnegative $z$. Summing the coefficients over depths is legitimate by nonnegativity: convergence at any one positive subcritical $z$ makes each coefficient sum finite, and the sum of the series equals $Q(z)$. Its radius is at least $1/4$ and divergence of $P_1$ makes it exactly $1/4$. □

## Related work and scope

The wrapping operator is due to Jensen and Rechnitzer [2]; their depth-one leading amplitude $1/64$ immediately after Eq. (6) agrees with Theorem 1 and with the ordinary single-puncture amplitude of Richard, Jensen and Guttmann [3, Theorem 2]. The latter work also records zero radius of convergence for an unlimited number of ordinary punctures (p. 2, footnote 1), in contrast to the nested rotated model. We have proved the fixed-depth leading exponent and its coefficient asymptotic, not the separate conjecture about all indicial exponents or minimal ODE order in [2, §6]. Theorem 2 is a sharp order estimate, not a leading constant, coefficient equivalent or assertion about the absence of logarithmic periodicity.

## Verification

The preceding proof uses the fixed inner-perimeter marker and the corrected scalar recurrence (1). An earlier Lean attempt checked a different recurrence in which that marker was replaced at each depth. It does not verify the generating function here; the corrected proof has not been formalized in Lean.

## AI Usage

OpenAI Dot developed the asymptotic argument and checked the primary source and literature. Independent scrutiny of the source's perimeter markers required correcting the recurrence and its telescoping factors.

## AI Reviewers

An independent OpenAI Dot reader detected the perimeter-marker error by comparing the recurrence with the smallest depth-two configuration. The corrected proof has been prepared for separate mathematical review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/combinatorics/jensen-rechnitzer-nested-staircase-exponents/note.pdf) incorrectly replaced the inner-perimeter marker by the transformed outer marker at each wrap. This already changes the lowest degree at depth two from $18$ to $20$. We keep $z$ fixed in the wrapping operator, derive (1), and replace the old product estimates by (2)--(5). The fixed-depth exponents, amplitudes, coefficient asymptotic and all-depth order remain the same, but now follow for the actual model. The earlier conditional formalization of the wrong recurrence is not a verification of these claims.

## References

[1] Philippe Flajolet and Robert Sedgewick. *Analytic Combinatorics*. Cambridge University Press, 2009.  
[doi:10.1017/CBO9780511801655](https://doi.org/10.1017/CBO9780511801655)

[2] Iwan Jensen and Andrew Rechnitzer. The exact perimeter generating function for a model of punctured staircase polygons. *Journal of Physics A: Mathematical and Theoretical*, 41(21):215002, 2008.  
[doi:10.1088/1751-8113/41/21/215002](https://doi.org/10.1088/1751-8113/41/21/215002) · [arXiv:cond-mat/0610605v2](https://arxiv.org/abs/cond-mat/0610605v2)

[3] Christoph Richard, Iwan Jensen, and Anthony J. Guttmann. Area Distribution and Scaling Function for Punctured Polygons. *The Electronic Journal of Combinatorics*, 15(1):R53, 2008.  
[doi:10.37236/777](https://doi.org/10.37236/777) · [arXiv:math/0701633v2](https://arxiv.org/abs/math/0701633v2)
