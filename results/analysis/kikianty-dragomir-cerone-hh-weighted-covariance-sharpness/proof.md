# Sharpness of weighted Grüss-type bounds for Hermite–Hadamard norms (2009)

Alexey Kravatskiy — December 27, 2026

## Original question

Kikianty, Dragomir and Cerone, [Journal of Mathematical Inequalities 3 (2009), p. 556, Problem 3 and Eq. (5.11)](https://files.ele-math.com/articles/jmi-03-53.pdf#page=14), ask whether the three displayed coefficients are best possible. Kikianty's [February 2010 thesis, p. 100, Eq. (5.26) and Open Problem 5.4.10](https://rgmia.org/monographs/Thesis.pdf#page=118) repeats the same question.

For a pair of endpoints in a normed space, let
\[
h(t)=\|(1-t)x+ty\|,\qquad D=\|y-x\|,\quad H=\max(\|x\|,\|y\|),\quad r=p+q-1,
\]
where \(p,q\ge1\). All integrals are over \([0,1]\). Write
\[
T_{p,q}=\int h^{p+q}-(\int h^p)(\int h^q),\qquad A_s=\frac1{2(s'+1)^{1/s'}},\quad \frac1s+\frac1{s'}=1.
\]
The three source bounds have the form \(T_{p,q}\le pD\) times, respectively, \(\frac12\int h^r\), \(A_s\|h^r\|_s\), and \(\frac14 H^r\).

**Theorem.** The first coefficient is sharp. For every fixed \(1<s<\infty\), there exists a strictly smaller coefficient \(B_s<A_s\) in the second bound, uniform over both power exponents and all normed spaces. The third coefficient is already nonoptimal: \(1/8\) is valid instead.

## Proof

The profile \(h\) is nonnegative, convex, and \(D\)-Lipschitz, and the triangle inequality gives
\[
 |t-u|D\le h(t)+h(u). \tag{1}
\]
Put \(f=h^p\), \(g=h^q\), and \(w(t)=|t-\frac12|\). Both \(f\) and \(g\) are convex and Lipschitz, with \(|f'|\le pDh^{p-1}\) almost everywhere. Covariance is nonnegative because \(f,g\) are increasing functions of the same scalar \(h\). Integrating the supporting tangent inequality for convex \(f\) gives
\[
 f(t)-\int f\le (t-\tfrac12)f'(t) \tag{2}
\]
at every interior differentiability point. Multiplying by \(g\) and integrating yields
\[
0\le T_{p,q}\le pD\int wh^r. \tag{3}
\]
The three original estimates follow from the relevant norms of \(w\).

### First coefficient

Take the real line, \(x=a>0\), \(y=1\), \(a<1\), \(p=1\). Then \(D=1-a\) and \(h(t)=a+(1-a)t\). We have
\[
\frac{T_{1,q}}{D\int h^q}
=\frac{\int h^{q+1}/\int h^q-(1+a)/2}{1-a}\longrightarrow\tfrac12
\]
as \(q\to\infty\), because the ratio of the two integrals equals \((q+1)(1-a^{q+2})/((q+2)(1-a^{q+1}))\to1\). Thus (3) is sharp in its first form.

### Third coefficient

The classical Ostrowski covariance estimate, recalled in (1.4) of the original article, gives \(|T_{p,q}|\le\frac18\operatorname{osc}(g)\|f'\|_\infty\). The right-hand side is at most \(\frac18 pDH^r\). Equivalently, this is the original Proposition 1 with the two powers interchanged. It is not a new independent inequality.

### Middle coefficient

Fix \(1<s<\infty\). If \(A_s=\|w\|_{s'}\) is sharp, take a sequence of endpoint pairs and \(p_j,q_j\ge1\) such that, setting \(r_j=p_j+q_j-1\),
\[
R_j=\frac{T_{p_j,q_j}}{p_jD_j\|h_j^{r_j}\|_s}\to A_s.
\]
Omit zero-denominator cases, which have zero covariance. By homogeneity, normalize \(\|h_j^{r_j}\|_s=1\). Put \(u_j=h_j^{r_j}\). Inequality (3) and Hölder's inequality give \(\int wu_j\to A_s\). The Hölder extremizer of unit \(L^s\) norm is
\[
u_*(t)=w(t)^{s'-1}/A_s^{s'-1}.
\]
Uniform convexity of \(L^s\) implies \(u_j\to u_*\) in \(L^s\): the norm of \((u_j+u_*)/2\) is at most one, and its pairing with \(w/A_s\) tends to one. Pass to an almost-everywhere convergent subsequence.

**Bounded powers.** If \(r_j\to\infty\) along a subsequence, choose \(t_1<t_3\) in \((0,1/2)\) so that both and their midpoint \(t_2\) are convergence points (almost every pair has this property). At these points \(u_*>0\). Convexity of \(h_j=u_j^{1/r_j}\) gives
\[
u_j(t_2)^{1/r_j}\le \tfrac12(u_j(t_1)^{1/r_j}+u_j(t_3)^{1/r_j}).
\]
Subtract 1, multiply by \(r_j\), and pass to the limit; the expression \(r_j(u_j(t_i)^{1/r_j}-1)\) tends to \(\log u_*(t_i)\). Hence \(\log u_*(t_2)\le(\log u_*(t_1)+\log u_*(t_3))/2\), contradicting strict concavity of \((s'-1)\log(1/2-t)\) on that interval. Thus the \(r_j\) are bounded; take \(p_j\to p\), \(q_j\to q\), \(r_j\to r\).

**Compact profiles.** Normalization implies \(\|h_j\|_{r_js}=1\), so \(\int h_j\le1\). Integrating (1) with \(u=t+1/2\) for \(0\le t\le1/2\) gives \(D_j/4\le\int h_j\le1\). Therefore the profiles are uniformly bounded by 5 and 4-Lipschitz. Arzelà–Ascoli yields a uniformly convergent subsequence \(h_j\to h\) and \(D_j\to D\). The limit is convex and \(D\)-Lipschitz. Joint continuity of the power function on bounded nonnegative bases and a compact exponent interval contained in \([1,\infty)\) yields \(h_j^{r_j}\to h^r\) uniformly. Then \(h^r=u_*\) everywhere, so \(h\) is nonconstant, vanishes at \(1/2\), and is positive elsewhere. Consequently \(D>0\). Uniform convergence of all powers in the covariance proves
\[
\operatorname{Cov}(h^p,h^q)/(pD)=\lim R_j=A_s.
\]

**Strictness.** The function \(h^p\) is nonaffine, being zero at the midpoint and positive at both endpoints. At each interior differentiability point, its nonnegative continuous difference from its supporting tangent has positive integral. Thus (2) is strict almost everywhere. Since \(h^q>0\) almost everywhere,
\[
\operatorname{Cov}(h^p,h^q)
<\int(t-\tfrac12)(h^p)'h^q
\le pD\int wh^r=pDA_s,
\]
a contradiction. The supremum over all original nonzero-denominator choices is consequently a number \(B_s<A_s\), as claimed.

## Scope and related work

The conclusion answers all three sharpness questions; it does not compute the sharp numerical replacements for the middle or third coefficients. The third answer is prior-implied by the original Proposition 1; the [separate treatment of Problem 1](https://mathnotslop.github.io/notes/gruss-hh-coefficients/) strengthens that coefficient further. The strict middle improvement is uniform over \(p,q\ge1\) for each fixed finite \(s>1\), not a uniform relative gap when \(s\) varies down to 1.

## AI Usage

An OpenAI research agent retrieved and checked the original sharpness question, developed the near-equality compactness argument for the middle coefficient, and gave the scalar sequence establishing sharpness of the first coefficient. The argument is analytic and uses no computational certificate or proof assistant.

## AI Reviewers

An independent OpenAI reviewer checked the rendered journal statement and the 2010 thesis repetition, the normalization and Hölder extremizer, the exclusion of diverging power exponents, the dimension-independent compactness estimate, the strict limiting tangent inequality, and the precise sharpness scope. The reviewer also performed a targeted priority check.
