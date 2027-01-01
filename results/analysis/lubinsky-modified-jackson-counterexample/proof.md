# Polynomial density does not imply the modified Jackson inequality (2006)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

## Abstract

We disprove Doron S. Lubinsky's 2006 proposed modified Jackson inequality by constructing a positive smooth even weight dominated by a Gaussian for which polynomials are dense in weighted $L^2$. The estimate fails at every fixed degree and every positive tail radius, with an arbitrarily large finite derivative coefficient. We also prove that polynomial density gives the modified estimate if an anchored Hardy inequality holds.

For a continuous weight $W:\mathbb R\to(0,\infty)$ write

$$
E_{n,p}(f)_W=\inf_{\deg P\le n}\|(f-P)W\|_{L^p(\mathbb R)}.
$$

Doron S. Lubinsky [3, Remark (d) following Corollary 1.3, author manuscript p. 5] proposed the following modification of Jackson's inequality.

> Does density of the polynomials in the weighted space imply
>
> $$
> E_{n,p}(f)_W\le\eta_n\|f'W\|_p+\|fW\|_{L^p(\{|x|\ge\xi_n\})},\tag{1}
> $$
>
> where $\eta_n>0$ tends to zero and $\xi_n>0$ increases to infinity, independently of the absolutely continuous function $f$ with finite $\|f'W\|_p$?
>
> [Lubinsky, Remark (d), author manuscript p. 5 (2006), paraphrased](https://lubinsky.math.gatech.edu/Research%20papers/WhichWeightsAdmitJackson05Annette.pdf#page=5).

We consider $1\le p\le\infty$ and disprove the proposed general implication at $p=2$, using smooth compactly supported test functions. The coefficient of the tail term in (1) is one. Lubinsky's separate Theorem 1.4 [3] distinguishes the ordinary $L^1$ and $L^\infty$ Jackson theorems using perturbations of the Gaussian, and his later result [4] characterizes ordinary $L^p$ Jackson estimates by vanishing Hardy quantities. Neither supplies the proposed tail estimate. For the specific weight $e^{-|x|}$, Szabados [6, Theorem 2, p. 6] proves a related uniform estimate with the localized derivative of order $r\ge1$, including $r=1$, and a constant multiplying the sum of derivative and tail terms. Our counterexample shows that even an arbitrarily large finite derivative coefficient cannot rescue the coefficient-one tail term for general positive weights.

## Counterexample in the quadratic norm

**Theorem 1.** There is a smooth strictly positive even weight $W\le G$, where $G(x)=e^{-x^2}$, equal to $G$ on $[-1,1]$, such that the polynomials belong to and are dense in $L^2(W^2dx)$, and for every integer $d\ge0$ and real $R>0$,

$$
\sup_{\substack{f\in C_c^\infty(\mathbb R)\\ f'\not\equiv0}}
 \frac{E_{d,2}(f)_W-\|fW\|_{L^2(\{|x|\ge R\})}}{\|f'W\|_2}
 =+\infty.                                                  \tag{2}
$$


*Proof.* The strategy is to make the approximating polynomials orthogonal to carefully chosen smooth test functions that are constant and nonzero near the origin. Every change of a test function takes place in a valley of the weight. Its derivative cost can therefore be made arbitrarily small without removing the weighted mass at the origin.

Choose a smooth transition $S:\mathbb R\to[0,1]$ which equals zero for $t\le0$, equals one for $t\ge1$, and satisfies $0<S(t)<1$ for $0<t<1$. Such a function is obtained from the standard flat function $e^{-1/t}$ for $t>0$ and zero otherwise. Use $s=x^2$ so that every cutoff below is smooth and even.

For each integer $j\ge0$ put

$$
B_j=10(j+2)^2,\quad A_{j,i}=B_j+4+5i\quad(0\le i\le j),
 \quad D_j=B_j+5j+8.
$$

Define a central cutoff and $j+1$ disjoint outer bumps by

$$
\chi_{j,0}(x)=1-S(s-B_j),\qquad
 \psi_{j,i}(x)=S(s-A_{j,i})[1-S(s-A_{j,i}-2)] .
$$

The central cutoff is one near the origin and zero for $s\ge B_j+1$. The $i$th outer bump vanishes outside $[A_{j,i},A_{j,i}+3]$ in the $s$ variable and equals one on $[A_{j,i}+1,A_{j,i}+2]$. All bumps take values in $[0,1]$.

To lower the weight exactly where the derivatives can be nonzero, let

$$
b_a(x)=S(s-a+1)[1-S(s-a-1)] .
$$

This band is one on $a\le s\le a+1$, zero outside $[a-1,a+2]$, and strictly less than one elsewhere. Use one band with $a=B_j$, and two bands with $a=A_{j,i},A_{j,i}+2$ for each outer bump. Set

$$
\begin{aligned}
 L_j(x)&=(1-b_{B_j}(x))\prod_{i=0}^j(1-b_{A_{j,i}}(x))(1-b_{A_{j,i}+2}(x)),\\
 F_{j,e}(x)&=L_j(x)+e(1-L_j(x)).
\end{aligned}
$$

For $0<e\le1$, $e\le F_{j,e}\le1$. The factor equals one for $s\le B_j-1$ and for $s\ge D_j$, and equals $e$ wherever any cutoff derivative is nonzero. Moreover, at $e=0$ it is positive on the open middle interval of each outer bump, $A_{j,i}+1<s<A_{j,i}+2$. The other bands vanish there and neither of that bump's bands is one.

Suppose the weight at the start of stage $j$ is a strictly positive smooth even function $W_j\le G$, equal to $G$ on $[-1,1]$, with $W_0=G$. Write $U_e=W_jF_{j,e}$. To cancel moments, consider the matrix with rows $k=0,\ldots,j$ and columns $i=0,\ldots,j$,

$$
M(e)_{k,i}=\int_{\mathbb R}(x^2)^k\psi_{j,i}(x)U_e(x)^2\,dx,
 \qquad
 h(e)_k=-\int_{\mathbb R}(x^2)^k\chi_{j,0}(x)U_e(x)^2\,dx.
$$

We first show $M(0)$ is nonsingular. Otherwise a nonzero left null vector would provide a nonzero polynomial $q(s)$ of degree at most $j$ such that

$$
\int_{\mathbb R}q(x^2)\psi_{j,i}(x)U_0(x)^2\,dx=0
 \quad(0\le i\le j).
$$

If $q$ had no root in $[A_{j,i},A_{j,i}+3]$, it would have one strict sign there by the intermediate value theorem. The other factors in the integrand are nonnegative and strictly positive at $x=\sqrt{A_{j,i}+3/2}$. The continuous integrand would thus have a nonzero integral with the same sign, which is impossible. Consequently $q$ has a root in each of $j+1$ pairwise disjoint intervals. This contradicts its degree bound.

Rather than divide by a determinant, let $\alpha(e)=\det M(e)$ and let $\beta_i(e)$ be the determinant obtained by replacing column $i$ of $M(e)$ by $h(e)$. Cramer's identity $M(e)\beta(e)=\alpha(e)h(e)$ gives exact zero even moments for

$$
f_{j,e}=\alpha(e)\chi_{j,0}+\sum_{i=0}^j\beta_i(e)\psi_{j,i}
$$

at every real $e$. The moment entries are quadratics in $e$: expand $U_e^2$ in $e$ and integrate each compactly supported coefficient. Thus all determinants are continuous. Since $\alpha(0)\ne0$, there exist $\delta_j,a_j,K_j>0$ such that for $|e|<\delta_j$,

$$
|\alpha(e)|\ge a_j,\qquad
 |\alpha(e)|+\sum_i|\beta_i(e)|\le K_j.                      \tag{3}
$$

Every cutoff derivative is continuous and compactly supported. Choose $C_j>0$ bounding the absolute values of all of them. Then $|f_{j,e}|\le K_j$, $|f'_{j,e}|\le C_jK_j$, and $|f_{j,e}(x)|\ge a_j$ on $[-1,1]$. At every point where the derivative is nonzero the new weight equals $eW_j$, so

$$
|f'_{j,e}(x)U_e(x)|\le eC_jK_jG(x).
$$

Choose

$$
0<e_j=\min\left(\frac{\delta_j}{2},1,
                 \frac{a_j^2}{(j+1)C_jK_j^2}\right).
$$

Set $W_{j+1}=U_{e_j}$ and $f_j=f_{j,e_j}$. This makes the derivative bound

$$
|f'_j(x)W_{j+1}(x)|\le
           \frac{a_j^2}{(j+1)K_j}G(x).                     \tag{4}
$$

The stage weight inherits all the positivity, smoothness and central properties of $W_j$.

The inequality $D_j<B_{j+1}-1$ makes the stage choices permanent. Indeed $f_j$ and its derivative vanish for $x^2>D_j$ and all subsequent multiplicative factors are one for $x^2\le D_j$. For every fixed $x$, the weights are eventually constant in a neighborhood of $x$, since $B_j\to\infty$. The eventual weight $W$ is consequently smooth, strictly positive, even, bounded by $G$, and equal to $G$ on $[-1,1]$. All the moment equations and estimates of stage $j$ hold with $W$ in place of $W_{j+1}$. In particular,

$$
\int_{\mathbb R}x^{2k}f_j(x)W(x)^2\,dx=0\quad(0\le k\le j).
$$

The odd moments vanish by evenness. Hence $f_j$ is orthogonal to all polynomials of degree at most $j$, and all the integrals here are finite: each test function has compact support and every polynomial times $W$ is square-integrable by Gaussian domination. The identity

$$
\|(f_j-P)W\|_2^2=\|f_jW\|_2^2+\|PW\|_2^2
$$

shows that $E_{d,2}(f_j)_W=\|f_jW\|_2$ whenever $d\le j$, the zero polynomial attaining the infimum. If complex polynomials are permitted, their imaginary parts can only increase the squared error for these real test functions.

Let $I=\int_{\mathbb R}G^2>0$, $r=\min(1,R)>0$ and $b_r=\int_{-r}^rG^2>0$. By (3) and (4),

$$
\|f_jW\|_2\le K_j\sqrt I,\qquad
 \|f'_jW\|_2\le\frac{a_j^2\sqrt I}{(j+1)K_j}.
$$

The squared-norm difference between the whole line and the tail is at least $a_j^2b_r$. The tail norm is no larger than the whole-line norm. Dividing the squared difference by the sum of those two norms therefore gives

$$
E_{d,2}(f_j)_W-\|f_jW\|_{L^2(\{|x|\ge R\})}
   \ge\frac{a_j^2b_r}{2K_j\sqrt I}\qquad(j\ge d).
$$

The derivative is not identically zero since $f_j$ is nonzero near zero and vanishes for large $x$. It is continuous, and $W$ is positive, so its weighted norm is strictly positive. Taking the quotient yields the lower bound $(j+1)b_r/(2I)$, which tends to infinity. This proves the quantitative failure of the estimate.

It remains to establish polynomial density, without which (2) would not answer Lubinsky's question. We use the classical completeness of Hermite polynomials in the standard Gaussian space [5, Proposition 8.1.3, p. 92]. The change of variable $y=2x$ and multiplication by the normalizing constant give polynomial density in $L^2(G^2dx)$. This transfers to every positive continuous $W\le G$: for $f\in L^2(W^2dx)$ set $f_N=f\mathbf 1_{\{|f|\le N\}}$. The dominated convergence theorem gives $\|(f-f_N)W\|_2\to0$. Each bounded measurable $f_N$ is in $L^2(G^2dx)$ because the Gaussian has finite mass. For every $\epsilon>0$ choose $N$ with weighted truncation error $<\epsilon/2$, and a polynomial $P$ with $\|(f_N-P)G\|_2<\epsilon/2$. Then $\|(f-P)W\|_2<\epsilon$ by $W\le G$ and the triangle inequality. Thus the polynomials belong to and are dense in the required space. A measurable representative may be chosen for any element of the space, since the positive continuous weight has the same null sets as Lebesgue measure. ◻

The infinite supremum in (2) refutes (1) at $p=2$. In fact, for any single choice of finite $\eta_n$ and positive $\xi_n$ at degree $n$, (2) supplies a smooth compactly supported $f$ violating the proposed inequality.

## A sufficient extra condition

**Theorem 2.** Fix $1\le p\le\infty$. Let $W>0$ be continuous, with $W\in L^p(\mathbb R)$, and assume every compactly supported continuous function can be approximated arbitrarily closely by polynomials in the norm $\|fW\|_p$. Suppose there is $C\ge0$ such that

$$
\|(f-f(0))W\|_p\le C\|f'W\|_p                              \tag{5}
$$

for every locally absolutely continuous $f$ with $\|f'W\|_p<\infty$ (the norm on the left is finite). Then there exist positive sequences $\eta_n\to0$ and $\xi_n\uparrow\infty$ satisfying (1). In fact a polynomial of degree at most $n$ satisfies the stated upper bound.

The assumptions in this formulation follow from polynomial density in Lubinsky's relevant weighted space and the anchored Hardy estimate in the original comparison: constants belong to that space, and each compactly supported continuous function does as well. In the case $p=\infty$ it suffices to have density in the weighted space of continuous functions vanishing after multiplication by $W$ at infinity. For continuous functions, the supremum and essential supremum norms agree on the line and on the two closed tail rays.

*Proof.* Fix $R>0$ and $\epsilon>0$. First suppose $\|f'W\|_p\le1$. Equation (5) gives a finite weighted norm for $f-f(0)$ bounded by $C$; hence $fW$ is integrable in the relevant $L^p$ sense. If the tail norm $\|fW\|_{L^p(\{|x|\ge R\})}$ exceeds $C$, the constant polynomial $f(0)$ already gives (1) with derivative coefficient replaced by $\epsilon$. Otherwise,

$$
|f(0)|\|W\|_{L^p(\{|x|\ge R\})}
       \le \|fW\|_{L^p(\{|x|\ge R\})}+\|(f-f(0))W\|_p\le2C.
$$

The tail weight norm is finite and strictly positive, because the weight is strictly positive on, for instance, a nondegenerate interval beyond $R$. Thus in the remaining family both $\|fW\|_p$ and $\|f'W\|_p$ are uniformly bounded, with the first bounded by

$$
C+\frac{2C\|W\|_p}{\|W\|_{L^p(\{|x|\ge R\})}}.
$$

Let $\chi(x)=\max(0,\min(1,R+1-|x|))$. This continuous compactly supported cutoff equals one on $[-R,R]$ and takes values in $[0,1]$. On a compact nondegenerate interval containing its support the positive continuous weight is bounded below by some $m>0$ and above by a finite constant. The remaining family therefore has uniformly bounded unweighted $W^{1,p}$ norm there. Here local absolute continuity identifies the ordinary derivative almost everywhere with the weak derivative, and restriction to the open interval or its closure gives the same Lebesgue norm.

By the one-dimensional compact Sobolev embedding [1, Theorem 8.8(6),(7), pp. 212--213], the family has a finite net in unweighted $L^p$ on that interval for every positive radius, for all $1\le p\le\infty$. For $p=1$ use (7) with $q=1$; for $p>1$ use (6), and for finite $p$ use the continuous inclusion of the uniform norm into $L^p$ on a finite interval. For $p=\infty$ the uniform norm directly gives $L^\infty$. The centers can be taken from the family: cover the closure by balls of half the required radius and choose a member from each nonempty intersection. Since multiplication by $\chi W$ is bounded on that interval and zero outside it, the cutoffs $\chi f$ have a finite weighted $L^p$ net of radius $\epsilon/2$, with centers $\chi u_1,\ldots,\chi u_\ell$ from the cutoff family. Each center is continuous and compactly supported. By the density assumption choose a polynomial $P_i$ with $\|(\chi u_i-P_i)W\|_p<\epsilon/2$. Let $d$ be the maximum degree of these finitely many polynomials, with $d=0$ if the family is empty.

Given any normalized $f$ in the remaining family, choose its corresponding net center and polynomial. The identity

$$
f-P_i=(1-\chi)f+\chi(f-u_i)+(\chi u_i-P_i)
$$

bounds the approximation error by $\|fW\|_{L^p(\{|x|\ge R\})}+\epsilon$: the first summand vanishes on $[-R,R]$ and is dominated pointwise by $|fW|$ outside. Together with the constant-polynomial case this gives the same bound at degree $d$ for every normalized function.

For a general $f$ put $b=\|f'W\|_p$. If $b=0$, (5) makes the constant-polynomial error zero. If $b>0$, apply the normalized bound to $f/b$ and multiply its approximating polynomial by $b$. We obtain, for each fixed $R,\epsilon$, a degree bound $d$ independent of $f$ with

$$
E_{d,p}(f)_W\le\epsilon\|f'W\|_p+\|fW\|_{L^p(\{|x|\ge R\})}.        \tag{6}
$$

Indeed the proof constructs a polynomial satisfying the right-hand side, not just an infimum bound.

To choose one sequence of radii and derivative coefficients, for integers $k\ge0$ take $d_k$ as above for $R=k+1$ and $\epsilon=1/\max(k,1)$. For $n\ge0$ let $k(n)$ be the maximum of $\{k:0\le k\le n,\ d_k\le n\}$, with fallback zero for the empty set. These sets increase with $n$, and each fixed $k$ eventually belongs to them. Hence $k(n)$ is nondecreasing and tends to infinity. Define

$$
\xi_n=k(n)+1-\frac1{n+2},\qquad
 \eta_n=\frac{2\max(1,C)}{k(n)+1}.
$$

Both are positive, $\xi_n$ increases strictly to infinity, and $\eta_n\to0$. If $k(n)>0$, then $d_{k(n)}\le n$, $\xi_n\le k(n)+1$ and $\eta_n\ge1/k(n)$. Increasing the coefficient and enlarging the tail (by decreasing its starting radius) only weakens (6), so (1) holds. If $k(n)=0$, use (5) and the constant polynomial, since $\eta_n\ge C$ and the tail norm is nonnegative. This proves the claimed sequences and the stronger polynomial-witness formulation. ◻

## Related work

The counterexample concerns polynomial density alone, not the extra hypotheses in ordinary Jackson theorems. The compactness and Hardy approach in the recent finite-interval theory of Damelin [2] concerns ordinary estimates on a bounded open interval, rather than the coefficient-one tail term on the whole line.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3398a82ba193c9af2d939235949c3e5f790c98ec/results/analysis/lubinsky-modified-jackson-counterexample/lean) checks the separated cutoffs, moment nondegeneracy and determinant cancellation, continuity and recursive choice of the weight, the orthogonality identity and quantitative quotient, Gaussian density transfer, and the complete sufficient-condition proof including the endpoint exponents and the diagonal sequence. The two main declarations expose only the classical external results actually used: Gaussian polynomial completeness [5, Proposition 8.1.3] in Theorem 1, and unweighted compact interval Sobolev embedding [1, Theorem 8.8(6),(7)] in Theorem 2. The positive theorem constructs an actual finite-error polynomial, not just an infimum in an auxiliary encoding of norms. All weighted, cutoff and tail manipulations are proved. No necessity is asserted for (5).

The earlier [SYK_CLT formalization of Gaussian polynomial and Hermite density](https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/01346940e67ed00d5b9773c7251ad23603ea73d4/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L398) (8 October 2026) covers the generic fixed-Gaussian input after specializing to one coordinate and rescaling. The [Erdős 287 formalization of interval compactness](https://github.com/Galuisss/erdos-287-lean/blob/5c8d4de04cfcc78f4fe458a526186930c3f3a6ef/Erdos287/SpectralGap/IntervalH1Compact.lean#L24) for complex $C^1$ functions with $L^2$ budgets and the [Helly selection theorem](https://github.com/christoph-ke/christodoulou-1993-lean/blob/cf302e67ef10fe1d31fe82b70671c8187caf2686/ChristodoulouBV/ForMathlib/BoundedVariation/Helly.lean#L34) for bounded-variation functions are related compactness ingredients, not the full all-exponent interval input. These sources are not imported or replayed here. All fourteen modules were independently replayed and the eight reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original weight construction, revised the proof and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, two established inputs and formal coverage, independently replaying all fourteen modules. This is not human peer review.

## Revision history

The revision specifies separated cutoffs, uses determinant cancellation without division and transfers Gaussian polynomial density via bounded truncations. The Hardy argument includes the endpoint exponents and strict radius sequence. The mathematical conclusions of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/lubinsky-modified-jackson-counterexample/note.pdf) are unchanged.

## References

1. Haim Brezis. *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Universitext. Springer, 2011. [doi:10.1007/978-0-387-70914-7](https://doi.org/10.1007/978-0-387-70914-7).
2. Steven B. Damelin. Which Weights on a Finite Interval Admit $L_p$ Jackson Theorems? Hardy Inequalities, Compactness, and Endpoint Interpolation, 2026. [arXiv:2612.42889v1](https://arxiv.org/abs/2612.42889v1).
3. Doron S. Lubinsky. Which weights on $\mathbb R$ admit Jackson theorems? *Israel Journal of Mathematics*, 155:253–280, 2006. [doi:10.1007/BF02773956](https://doi.org/10.1007/BF02773956).
4. Doron S. Lubinsky. Which weights on $\mathbb R$ admit $L_p$ Jackson theorems? *Rocky Mountain Journal of Mathematics*, 39(1):165–192, 2009. [doi:10.1216/RMJ-2009-39-1-165](https://doi.org/10.1216/RMJ-2009-39-1-165).
5. Alessandra Lunardi, Michele Miranda, Diego Pallara. [*Infinite Dimensional Analysis*](https://www.mathematik.tu-darmstadt.de/media/analysis/lehrmaterial_anapde/hallerd/Lectures.pdf). Lecture notes, 19th Internet Seminar, 2016.
6. J. Szabados. Jackson–Favard type problems for the weight $\exp(-|x|)$ on the real line. *Journal of Mathematical Analysis and Applications*, 485(2):123807, 2020. [doi:10.1016/j.jmaa.2019.123807](https://doi.org/10.1016/j.jmaa.2019.123807).
