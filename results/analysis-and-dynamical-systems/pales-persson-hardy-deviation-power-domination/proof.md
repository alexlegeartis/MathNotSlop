# Hardy deviation means without power-mean domination (2004)

Note 835. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

*Abstract.* We prove that for every $H>1$ there is a homogeneous concave deviation mean with Hardy constant exactly $H$ that cannot be bounded, even up to a constant factor, by any power mean of order less than one. This refutes the proposed necessary condition in Open Problem 1 of Páles and Persson (2004). We use the established criterion of Páles and Pasteczka and a logarithmic tail with an explicit primitive.

For a positive vector $x=(x_1,\ldots,x_n)$, write 

$$
P_p(x)=\left(\frac1n\sum_{i=1}^{n} x_i^p\right)^{1/p}\quad(p\ne0),\qquad
P_0(x)=\exp\left(\frac1n\sum_{i=1}^{n}\log x_i\right).
$$

 A mean $M$ is Hardy if there is a finite $H$ such that, for every positive summable sequence $x$, 

$$
\sum_{n\ge1}M(x_1,\ldots,x_n)\le H\sum_{n\ge1}x_n.
$$

 The least such $H$ is its Hardy constant. A deviation $E(x,y)$ vanishes on the diagonal and is continuous and strictly decreasing in $y$ on $(0,\infty)$ for each fixed $x>0$. Its mean is the unique positive root of $\sum_i E(x_i,y)=0$.

Páles and Persson [\[6, Theorem 1 and Remark 1, pp. 524--525\]](https://doi.org/10.1017/S0004972700034778) establish a necessary comparison with the arithmetic mean and a sufficient comparison with a subcritical power mean. In Open Problem 1 they ask whether the sufficient condition is also necessary: 

> Is a deviation mean Hardy if and only if $M(x)\le C P_p(x)$ holds for some $p<1$ and finite $C>0$, for all finite positive vectors $x$? [Páles and Persson, Open Problem 1, p. 525 (2004), paraphrased](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3390C97FE7E0C3FC07A3C1BAF1DE1394/S0004972700034778a.pdf/hardytype_inequalities_for_means.pdf#page=5).

 Sufficiency follows by summing the comparison inequality and the classical Hardy--Landau--Carleman--Knopp inequalities for all real $p<1$; see [\[6, Theorem A, p. 522\]](https://doi.org/10.1017/S0004972700034778) and [\[3, Eq. (1), p. 585\]](https://files.ele-math.com/articles/mia-21-43.pdf). The sharp constants for the power means are $(1-p)^{-1/p}$ for $p\ne0$ and $e$ for $p=0$. We show that the converse fails even when homogeneity, concavity and the exact Hardy constant are prescribed.

**Theorem 1.** For every $H>1$ there is a homogeneous concave Hardy deviation mean of constant $H$ such that, for each $p<1$, the ratios $M(x)/P_p(x)$, over all finite positive vectors, are unbounded.

Let $f:(0,\infty)\to\mathbb R$ be continuous and strictly increasing, with $f(1)=0$. Then $E(x,y)=f(x/y)$ is a deviation. Its sum is strictly decreasing and has opposite weak signs at the minimum and maximum of the entries. The intermediate value theorem therefore gives the unique positive root $M_f(x)$. Rescaling all entries rescales the root by the same factor.

**Lemma 1.** For $0<r<1$, a uniform bound $M_f(x)\le C P_r(x)$ in all lengths exists if and only if $f(t)=O(t^r)$ as $t\to\infty$.

*Proof.* Suppose first that the growth bound holds. Choose $0<\delta<1$ and $b_0=-f(\delta)/2>0$. By monotonicity below $\delta$, boundedness on compact intervals above $\delta$, and the growth condition at infinity, there is $K>0$ such that 

$$
f(t)\le Kt^r-b_0\quad(t>0).
$$

 At $y=M_f(x)$, summing this inequality over $t=x_i/y$ gives 

$$
0\le K y^{-r}\sum_i x_i^r-nb_0,
$$

 hence $y\le(K/b_0)^{1/r}P_r(x)$.

Conversely, suppose the uniform comparison holds; positivity forces $C>0$. Choose $0<\delta<\min(1,C^{-1})$, put $q=-f(\delta)>0$, and, for $t\ge1$, put $m=\lfloor f(t)/q\rfloor$. For the vector $(t,\delta,\ldots,\delta)$ of length $m+1$, the deviation sum at $1$ equals $f(t)-mq\ge0$, so its mean is at least $1$. The assumed comparison yields 

$$
t^r+m\delta^r\ge(m+1)C^{-r}.
$$

 Thus $t^r\ge(m+1)(C^{-r}-\delta^r)$. As $m+1>f(t)/q$ and the coefficient in parentheses is positive, this implies $f(t)=O(t^r)$. This proves the equivalence. $\square$

The restriction to positive comparison exponents loses nothing. Indeed, $P_p\le P_r$ for $p\le r$, $r>0$. For completeness, put $y=P_r(x)$, $z_i=(x_i/y)^r$, and $q=p/r$; the average of the $z_i$ is one. When $0<q\le1$, Bernoulli's inequality $z^q\le1+q(z-1)$ gives the comparison after averaging. When $q<0$, the inequality reverses, since 

$$
z^q=e^{q\log z}\ge1+q\log z\ge1+q(z-1).
$$

 Averaging and taking a negative power again gives $P_p\le y$. For $p=0$, average $\log z_i\le z_i-1$ and exponentiate. In particular any proposed bound at $p<1$ implies a bound at some $r\in(0,1)$.

*Proof of Theorem 1.* We construct a generator with a tail sufficiently large to violate the preceding growth condition, but whose Hardy integral is finite. Given $H>1$, set 

$$
a=H-1-\log H>0,\quad b=a+4,\quad k=\frac{a b^2}{b-1}.
$$

 The positivity of $a$ follows from $\log H<H-1$. Define 

$$
f(t)=
\begin{cases}
t-1,&0<t\le1,\\
k\left(\dfrac{t}{(b+\log t)^2}-\dfrac1{b^2}\right),&t\ge1 .
\end{cases} \tag{1}
$$

 The two pieces agree at $1$, so $f$ is continuous there and thus on $(0,\infty)$. On the right, with $d=b+\log t$, its derivative is $k(d-2)/d^3$. Because $d\ge b>4$, this derivative is positive and decreasing: the function $(d-2)/d^3$ has derivative $-2(d-3)/d^4$. Moreover 

$$
0<f'(t)\le\frac{k}{d^2}\le\frac{k}{b^2}
=\frac{a}{b-1}<1\qquad(t>1).
$$

 This is at most the left derivative $1$. To see the concavity directly, let $g(t)=f(t)-(t-1)$ on $[1,\infty)$. Then $g$ is concave, nonincreasing and $g(1)=0$. On the entire positive domain, (1) can be written as $f(t)=t-1+g(\max(1,t))$. Composition of a concave nonincreasing function with a convex function is concave (apply the convex inequality inside, followed by concavity). Thus $f$ is concave and strictly increasing. No differentiability at the splice is needed.

The corresponding mean $M_f$ is itself concave [\[3, Theorem 2.3, p. 591\]](https://files.ele-math.com/articles/mia-21-43.pdf#page=7). We give the perspective argument for arbitrary convex weights. For positive vectors $x,u$ and their roots $y,v$, let $w=\lambda y+(1-\lambda)v>0$ for $0\le\lambda\le1$. The ratios $(\lambda x_i+(1-\lambda)u_i)/w$ are the convex combinations of $x_i/y$ and $u_i/v$ with weights $\lambda y/w$ and $(1-\lambda)v/w$. Concavity of $f$ and the two root equations give 

$$
\sum_i f\left(\frac{\lambda x_i+(1-\lambda)u_i}{w}\right)\ge0.
$$

 Strict decrease in the root variable implies $M_f(\lambda x+(1-\lambda)u)\ge w$.

Páles and Pasteczka [\[3, Theorem 3.4, p. 594\]](https://files.ele-math.com/articles/mia-21-43.pdf) prove that a strictly increasing concave generator normalized by $f(1)=0$ gives a Hardy mean if and only if $\int_0^1 f(1/t)\,dt<\infty$, in which case its Hardy constant is the unique positive solution $c$ of 

$$
\int_0^c f(1/t)\,dt=0. \tag{2}
$$

 For $0<t\le1$, an antiderivative of $f(1/t)$ is 

$$
k\left(\frac1{b-\log t}-\frac{t}{b^2}\right).
$$

 It tends to zero as $t\downarrow0$. The integrand is nonnegative, so the finite improper integral equals its finite Lebesgue integral. Consequently 

$$
\int_0^1 f(1/t)\,dt=k\left(\frac1b-\frac1{b^2}\right)=a.
$$

 For $c\ge1$, the integrand on $[1,c]$ is $1/t-1$, giving 

$$
\int_1^c f(1/t)\,dt=\log c-c+1.
$$

 Our definition of $a$ makes (2) hold at exactly $c=H$. The published Hardy-constant theorem therefore gives the required finite constant $H$, including its optimality.

To complete the proof, fix $0<r<1$ and suppose that $f(t)\le Kt^r$ for all sufficiently large $t$. Put $t=e^s$ and take $s$ sufficiently large and positive. By (1), 

$$
k\left(\frac{e^s}{(b+s)^2}-\frac1{b^2}\right)\le Ke^{rs}.
$$

 Since $e^{rs}\ge1$, division by the positive factors gives 

$$
e^{(1-r)s}\le\left(\frac{K}{k}+\frac1{b^2}\right)(b+s)^2.
$$

 For $s\ge b$, the right-hand side is at most $4(K/k+1/b^2)s^2$, whereas the cubic term of the exponential series gives 

$$
e^{(1-r)s}\ge\frac{(1-r)^3s^3}{6}.
$$

 These two inequalities contradict each other for large $s$. Thus the growth condition in the lemma fails for every $r\in(0,1)$. By the lemma, and the power-mean comparison proved above, no bound $M_f\le C P_p$ can hold for any $p<1$. Positivity of $P_p$ converts nonexistence of a uniform bound into the unbounded ratios asserted in the theorem. All stated properties are proved for the explicit generator (1). $\square$

## Related work and scope

The root-sign comparison and use of repeated values have antecedents in Daróczy and Páles [\[1, Lemmas 3.3, 4.1 and Theorem 1, pp. 109--112\]](https://doi.org/10.5486/PMD.1982.29.1-2.11), who compare two normalized deviation means. A bound by $C P_r$ with $C\ne1$ is different: that comparison function need not itself be a mean. Our growth test treats this case.

Mulholland's theorem gives the corresponding characterization for quasi-arithmetic means; see [\[6, Theorem B\]](https://doi.org/10.1017/S0004972700034778). Páles and Pasteczka [\[2, Theorem 1.3, p. 1144\]](https://files.ele-math.com/articles/mia-19-84.pdf) revisit the necessary arithmetic domination and sufficient power domination for deviation means. Their integral criterion [\[3, Theorem 3.4\]](https://files.ele-math.com/articles/mia-21-43.pdf) is a special case of their later weighted theorem [\[4, Theorem 5.4, p. 987\]](https://files.ele-math.com/articles/mia-23-75.pdf) at unit weights. Pasteczka [\[7, Theorem 4.5, arXiv v2\]](https://arxiv.org/pdf/2003.10953v2) restates the criterion and extends it to integral deviation means. The criterion also appears in the work on concave majorants of homogeneous quasideviation means [\[5, Lemma 2.4\]](https://arxiv.org/pdf/2307.11559v1), which primarily estimates constants for nonconcave means. The construction here is concave, with a critical power tail of integrable logarithmic decay, and answers the necessity question rather than the separate questions concerning Gini means.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/28cbf5a46920c3d67fb071cbca40ffd63378b171/results/analysis-and-dynamical-systems/pales-persson-hardy-deviation-power-domination/lean) verifies genuine positive deviation roots, their existence, uniqueness, internality, homogeneity and concavity, both directions of the growth test, the explicit generator and its finite integral, the obstruction to every subcritical exponent, and power-mean ordering including negative and zero exponents. The prescribed-constant theorem uses one established input, Páles--Pasteczka's integral criterion [\[3, Theorem 3.4\]](https://files.ele-math.com/articles/mia-21-43.pdf), with the interval integrability hypotheses checked. The known sufficient direction uses a second established input, the classical power-mean Hardy inequalities [\[6, Theorem A\]](https://doi.org/10.1017/S0004972700034778). These statements are explicit premises, not re-proved in the formalization.

Related earlier Lean proofs include Tau Ceti's [all-real power-mean comparison](https://github.com/TauCetiProject/TauCeti/blob/e64ed566728c4e89ca151f7a8d1f1a26e7f606d5/TauCeti/Analysis/MeanInequalities/PowerMean.lean#L317) and the [positive-order Hardy--Landau inequality](https://github.com/73is37backwards/loose-ends/blob/fffe0da02e6ab33b70a01a6ceffaaf3e1b2190a4/problems/pasteczka_mixed_hardy/lean/Landau.lean#L195) in *loose-ends*. Together these give the finite Hardy bound for all $p<1$; they are not imported here and do not establish the deviation-mean criterion. All nine modules were independently replayed successfully; the 23 reported declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the generator and growth argument, revised the proof and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The integrated logarithmic tail in the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/cb3b22901371a3603cd2ac927da185cb4f94df72/results/analysis-and-dynamical-systems/pales-persson-hardy-deviation-power-domination/note.pdf) is replaced by a simpler generator with an explicit primitive, matching the formal proof. The prescribed-constant theorem and two-sided growth test are unchanged. We also included precise prior-work credit and verification.

## References

1. Z. Daróczy and Zs. Páles. *On comparison of mean values*. Publicationes Mathematicae Debrecen 29(1–2):107–115, 1982. [DOI:10.5486/PMD.1982.29.1-2.11](https://doi.org/10.5486/PMD.1982.29.1-2.11)
2. Zsolt Páles and Paweł Pasteczka. *Characterization of the Hardy property of means and the best Hardy constants*. Mathematical Inequalities & Applications 19(4):1141–1158, 2016. [DOI:10.7153/mia-19-84](https://doi.org/10.7153/mia-19-84) [arXiv:1512.07265v1](https://arxiv.org/abs/1512.07265v1)
3. Zsolt Páles and Paweł Pasteczka. *On the best Hardy constant for quasi-arithmetic means and homogeneous deviation means*. Mathematical Inequalities & Applications 21(2):585–599, 2018. [DOI:10.7153/mia-2018-21-43](https://doi.org/10.7153/mia-2018-21-43) [arXiv:1710.02060v2](https://arxiv.org/abs/1710.02060v2)
4. Zsolt Páles and Paweł Pasteczka. *On Hardy type inequalities for weighted quasideviation means*. Mathematical Inequalities & Applications 23(3):971–990, 2020. [DOI:10.7153/mia-2020-23-75](https://doi.org/10.7153/mia-2020-23-75) [arXiv:1910.05988v1](https://arxiv.org/abs/1910.05988v1)
5. Zsolt Páles and Paweł Pasteczka. *Estimating the Hardy constant of nonconcave homogeneous quasideviation means*. Annales Mathematicae Silesianae 38(1):78–92, 2024. [DOI:10.2478/amsil-2024-0004](https://doi.org/10.2478/amsil-2024-0004) [arXiv:2307.11559v1](https://arxiv.org/abs/2307.11559v1)
6. Zsolt Páles and Lars-Erik Persson. *Hardy-type inequalities for means*. Bulletin of the Australian Mathematical Society 70(3):521–528, 2004. [DOI:10.1017/S0004972700034778](https://doi.org/10.1017/S0004972700034778)
7. Paweł Pasteczka. *On the integral approach to means and their Hardy property*. Revista de la Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas 116(4):142, 2022. [DOI:10.1007/s13398-022-01282-w](https://doi.org/10.1007/s13398-022-01282-w) [arXiv:2003.10953v2](https://arxiv.org/abs/2003.10953v2)
