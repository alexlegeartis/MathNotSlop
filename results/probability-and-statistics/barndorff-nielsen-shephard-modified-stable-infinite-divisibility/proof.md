# Modified stable laws need not be infinitely divisible (2001)

Alexey Kravatskiy

Research led by OpenAI Dot

31 December 2026

## Abstract

We disprove the conjecture of Barndorff-Nielsen and Shephard that every modified stable law is infinitely divisible. An explicit family uses a fourth-power exponential tilt of a positive stable law whose stability index approaches one. The symmetric normal variance mixtures with these same mixing laws are also not infinitely divisible. Both assertions follow from complex zeros of the transforms, certified uniformly for the specified parameters.

## Original question

Let $0<\kappa<1$ and let $p(x;\kappa,\delta)$ be the positive stable density whose Laplace transform is $\exp(-\delta(2t)^\kappa)$, where $\delta>0$. Barndorff-Nielsen and Shephard introduced the modified stable family $\mathrm{MS}(\kappa,\nu,\gamma,\delta)$ with densities proportional to

$$
 x^{\nu+\kappa}e^{-\gamma^{1/\kappa}x/2}p(x;\kappa,\delta),\qquad x>0,
$$

where $\gamma\ge0$, $\nu\in\mathbb R$ and $\max(\gamma,-\nu)>0$ (equations (2.1)–(2.2)). They conjectured:

> We surmise that MS$(\kappa,\nu,\gamma,\delta)$ is infinitely divisible, and in fact selfdecomposable, for arbitrary values of the parameters.

[Barndorff-Nielsen and Shephard, Section 2, p. 4 (2001)](https://www.nuffield.ox.ac.uk/economics/papers/2001/w6/nmsprocnew1.pdf#page=4); [printed journal version, p. 3](https://probability.knu.ua/tims/issues-new/65/PDF/3.pdf#page=3).

Their normal modified stable law $\mathrm{NMS}(\kappa,\nu,\gamma,\beta,\mu,\delta)$ is the law of $\mu+\beta T+\sqrt{T}\,G$, where $T$ has the MS law and $G$ is independent standard normal. Section 10 of their paper also conjectures that MS and NMS laws can generally occur as the time-one laws of Lévy processes. We refute both infinite-divisibility assertions at the same parameters.

## Counterexamples

**Theorem.** Let $0<\lambda\le10^{-4}$ and put

$$
r=\frac52,\quad c=\frac{r^3}{2}=\frac{125}{16},\quad
\varepsilon=c\lambda^3,\quad\kappa=1-\varepsilon.
$$

Let $S_\kappa$ have the positive stable law with Laplace transform $\exp(-t^\kappa)$ and density $f_\kappa$. Let $T_\lambda$ have density

$$
\frac{x^4e^{-\lambda x}f_\kappa(x)}
 {\mathbb E[S_\kappa^4e^{-\lambda S_\kappa}]},\qquad x>0.
$$

Then neither $T_\lambda$ nor $\sqrt{T_\lambda}\,G$, for independent $G\sim N(0,1)$, is infinitely divisible. In the original notation, the MS parameters are

$$
\delta=2^{-\kappa},\quad \nu=4-\kappa,\quad\gamma=(2\lambda)^\kappa,
$$

and the NMS parameters have additionally $\beta=\mu=0$.

The normalizing constant is finite and strictly positive because $x^4e^{-\lambda x}$ is bounded on $[0,\infty)$ and $S_\kappa>0$ almost surely. All displayed parameters are admissible, in particular $\gamma>0$. The source's stable Laplace exponent is $t^\kappa$ at our choice of $\delta$, the exponential tilt is $e^{-\lambda x}$, and the density power is $\nu+\kappa=4$.

**Lemma.** If a real probability law is infinitely divisible and its moment-generating function $M(z)=\mathbb E e^{zX}$ is finite on a real open interval $J$, then $M$ has no zeros on the strip $\operatorname{Re}z\in J$.

**Proof.** For each positive integer $n$ choose a convolution-root law with moment-generating function $M_n$. By factorization of nonnegative expectations, $M(t)=M_n(t)^n$ for $t\in J$, and $M_n$ is finite there. Both functions are analytic on the strip: real exponential moments at two arguments strictly bracketing the real parts of a compact set dominate the integrands and their derivatives. The identity theorem gives $M=M_n^n$ throughout the strip. A zero of $M$ has finite positive order because $M$ is positive on $J$. Its order would be divisible by every $n$, a contradiction. $\square$

**Proof of the theorem.** Put $F_\kappa(t)=e^{-t^\kappa}$ for $\operatorname{Re}t>0$, with principal powers. Its identity with the stable Laplace transform extends from positive reals by analyticity. The derivatives can be computed under the expectation because $x^je^{-ax}$ is bounded for every $a>0$ and nonnegative integer $j$. For $Y_\lambda=\lambda T_\lambda$, write

$$
L_\lambda(s)=\mathbb E e^{-sY_\lambda}
=\frac{F_\kappa^{(4)}(\lambda(1+s))}{F_\kappa^{(4)}(\lambda)},
\qquad \operatorname{Re}s>-1. \tag{1}
$$

In particular the denominator is strictly positive. Differentiation gives

$$
\begin{aligned}
F_\kappa^{(4)}(t)&=e^{-t^\kappa}\kappa t^{\kappa-4}q_\varepsilon(\kappa t^\kappa),\\
q_\varepsilon(y)&=y^3+6\varepsilon y^2+\varepsilon(4+7\varepsilon)y+
\varepsilon(1+\varepsilon)(2+\varepsilon).
\end{aligned}\tag{2}
$$

Indeed, writing $A_j=\kappa\prod_{\ell=1}^{j-1}(\ell-\kappa)t^{\kappa-j}$, the $j$th derivative of $\log F_\kappa$ is $(-1)^jA_j$. The fourth derivative divided by $F_\kappa$ equals $A_1^4+6A_1^2A_2+3A_2^2+4A_1A_3+A_4$. This leads to (2) after factoring $\kappa t^{\kappa-4}$.

The key is to balance the cubic and constant terms of $q_\varepsilon$ by the choice $\varepsilon=c\lambda^3$. For $\operatorname{Re}w>0$ define

$$
H_\lambda(w)=\lambda^{-3}q_\varepsilon(\kappa\lambda^\kappa w^\kappa).
$$

Thus

$$
\begin{aligned}
H_\lambda(w)={}&\kappa^3\lambda^{-3\varepsilon}w^{3\kappa}
+6c\kappa^2\lambda^{2-2\varepsilon}w^{2\kappa}\\
&+c(4+7\varepsilon)\kappa\lambda^{1-\varepsilon}w^\kappa
+c(1+\varepsilon)(2+\varepsilon).
\end{aligned}
$$

Since $\varepsilon\log\lambda\to0$, this converges locally uniformly as $\lambda\downarrow0$ to $H_0(w)=w^3+r^3$. Its simple zero $w_0=r e^{i\pi/3}=5/4+i5\sqrt{3}/4$ lies in $\operatorname{Re}w>1$. We now certify a nearby zero for the entire claimed parameter range, not just a limiting law.

Let $D=\{w:|w-w_0|\le1/100\}$. Throughout $D$, $\operatorname{Re}w\ge1.24$, $1<|w|<3$ and $|\log w|<3$. On its boundary the distances from the other two zeros of $H_0$ are both at least $r\sqrt3-0.01$, so

$$
|H_0(w)|\ge0.01(r\sqrt3-0.01)^2>0.16.
$$

For $0<\lambda\le10^{-4}$ we have $\varepsilon<8\cdot10^{-12}$ and $\varepsilon|\log\lambda|<10^{-9}$, using the monotonic increase of $\lambda^3\log(1/\lambda)$ on this interval. In particular $\lambda^{-\varepsilon},\lambda^{-2\varepsilon}<2$ and $|\log\kappa|\le2\varepsilon$.

The first term of $H_\lambda$ equals $w^3e^E$ with $E=3(\log\kappa-\varepsilon\log\lambda-\varepsilon\log w)$ and $|E|<4\cdot10^{-9}$. The error from $w^3$ is less than $27\cdot8\cdot10^{-9}<10^{-6}$ by $|e^E-1|\le2|E|$. The second and third terms, respectively, have moduli less than

$$
6\cdot8\cdot10^{-8}\cdot2\cdot9<10^{-5},\qquad
8\cdot5\cdot10^{-4}\cdot2\cdot3=0.024.
$$

The constant-term error from $r^3$ is $c(3\varepsilon+\varepsilon^2)<10^{-8}$. Thus $|H_\lambda-H_0|<0.025<0.16$ on the boundary of $D$. Rouché's theorem gives exactly one zero counted with multiplicity inside $D$, a simple zero $w_\lambda$.

Now set $s_\lambda=w_\lambda-1$. Then $\operatorname{Re}s_\lambda>0.24$ and (1)–(2) give $L_\lambda(s_\lambda)=0$. Applying the lemma to the Laplace transform (equivalently the moment-generating function at $-s_\lambda$) proves that $Y_\lambda$, and therefore $T_\lambda$, is not infinitely divisible.

For the normal mixture let $Z_\lambda=\sqrt{Y_\lambda}\,G$. The exponential moment at any real $u$ with $|u|<\sqrt2$ is finite: conditional Gaussian integration gives $\mathbb E e^{uZ_\lambda}=\mathbb E e^{u^2Y_\lambda/2}<\infty$ by (1). On the strip $|\operatorname{Re}z|<\sqrt2$, conditional complex Gaussian integration is therefore justified by absolute integrability, and

$$
M_{Z_\lambda}(z)=L_\lambda(-z^2/2).
$$

Indeed $\operatorname{Re}(-z^2/2)>-1$ on this strip. Choose a complex root $z_\lambda$ of $z_\lambda^2=-2s_\lambda$. The identity

$$
(\operatorname{Re}z_\lambda)^2=|s_\lambda|-\operatorname{Re}s_\lambda
$$

shows that this root belongs to the strip: at $s_0=w_0-1$, $\operatorname{Re}s_0=1/4$ and $|s_0|=\sqrt{19}/2<11/5$. Since $|s_\lambda-s_0|<0.01$, we have

$$
|s_\lambda|-\operatorname{Re}s_\lambda<2.2-0.25+0.02=1.97<2.
$$

Thus $M_{Z_\lambda}(z_\lambda)=0$. The lemma disproves infinite divisibility of $Z_\lambda$, and scaling gives the same conclusion for $\sqrt{T_\lambda}\,G$. $\square$

The scale balance also explains the construction. Equations (1)–(2) give, locally uniformly for $\operatorname{Re}s>-1$,

$$
L_\lambda(s)\longrightarrow\frac{1+r^3(1+s)^{-3}}{1+r^3}\quad
\text{as }\lambda\downarrow0.
$$

To see this, substitute $t=\lambda w$ into (2): its right side equals $e^{-(\lambda w)^\kappa}\kappa\lambda^{-\varepsilon}w^{\kappa-4}H_\lambda(w)$, which tends to $1+r^3/w^3$. The limit is a mixture of a mass at zero and a gamma law of shape $3$ and rate $1$. Such Bernoulli–gamma mixtures are already known to fail infinite divisibility ([Pakes, Example 5](https://doi.org/10.1155/2014/703697)). The proof above certifies the zeros for finite parameters, including those of the normal mixture.

Since selfdecomposable laws are infinitely divisible, the stronger universal selfdecomposability conjecture fails as well. This argument does not assert a classification of all modified stable laws.

## Related Work

The source already records infinite divisibility and selfdecomposability in several special cases, including the generalized inverse Gaussian and ordinary tempered stable subfamilies, and discusses results of Bondesson on negative powers and reciprocal-integer stability indices. [Bosch and Simon's theorem](https://doi.org/10.1007/s11512-015-0216-0) strengthens the positive regime: a positive stable density is hyperbolically completely monotone (HCM) precisely for $\kappa\le1/2$. Multiplication by $x^a e^{-bx}$ with $b\ge0$ preserves HCM whenever the density can be normalized, since the product of the two additional factors at $uv,u/v$ is $u^{2a}e^{-bu(v+v^{-1})}$. Hence in that regime the admissible modified stable densities are HCM and give selfdecomposable generalized gamma convolutions.

[Favaro, Nipoti and Teh](https://doi.org/10.1214/15-EJS1033) (Proposition 1 and (5), (8)–(13)) derived transform and coefficient formulas for Erlang-tilted positive stable laws, the family containing our fourth-power tilt. They give a simulation method based on exponential tilting and a finite mixture of gamma distributions. [Pakes](https://doi.org/10.1155/2014/703697) (Examples 5–6 and (20)) discusses the non-infinitely-divisible Bernoulli–gamma mixture of shape greater than two and uses complex zeros to prove that length-biasing an infinitely divisible mixture of two gamma laws of shape two can destroy infinite divisibility. These are closely related antecedents, including the zero mechanism, but do not give the present modified stable counterexamples. [Devroye](https://doi.org/10.1145/1596519.1596523) (Remark 5) treats separate exponential and polynomial tilts; [Qu, Dassios and Zhao](https://doi.org/10.1145/3449357) give further exact simulation methods for exponential and gamma-tilted stable laws. [Grabchak](https://arxiv.org/abs/2611.11109v1) (Section 5) studies first size biases of rapidly decaying tempered stable distributions, not the fourth density-power tilt here. The differentiation formula (2) is an instance of established machinery. The new step is the near-one balance of its coefficients, yielding a certified complex zero for both the modified stable law and the normal mixture.

## AI Usage

OpenAI Dot developed the explicit parameter family, the estimates for the transform zeros and the normal-mixture argument, and examined the original problem and related literature.

## AI Reviewers

An independent OpenAI Dot reviewer checked the source conjecture, the analytic estimates and the related literature.
