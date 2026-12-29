# An Endpoint Obstruction to Generalized Trigonometric–Hyperbolic Monotonicity (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For the generalized trigonometric and hyperbolic functions of order $p>1$, the logarithmic ratio $\ln(x/\sin_p x)/\ln\cosh_p x$ decreases near the right endpoint $b_p=\pi_p/2$ whenever $b_p\ge e$. In particular, $p=4/3$ refutes the universal monotonicity conjecture posed by Huang, Yin, Wang and Lin in 2018. It also contradicts the identical affirmative statement published by Darkunde and Ghodechor in 2026. A separate endpoint calculation identifies the failure of a supporting lemma and of the derivative-ratio monotonicity used in the latter proof.

## Original question

Huang, Yin, Wang and Lin ([Conjecture 4.1, p. 7](https://journalofinequalitiesandapplications.springeropen.com/counter/pdf/10.1186/s13660-018-1644-8#page=7), published 2 March 2018) asked:

> For all $x\in(0,\frac{\pi_p}{2}]$ and $p\in(1,2]$, is the function $\frac{\ln\frac{x}{\sin_p x}}{\ln\cosh_p x}$ strictly increasing?

The question uses the usual generalized sine and hyperbolic cosine of Lindqvist's type ([1995](https://www.dma.unina.it/~ricerchedimatematica/Number44.html); [2014](https://doi.org/10.1016/j.jmaa.2013.07.021)). Darkunde and Ghodechor ([Theorem 4.1, p. 28](https://drna.padovauniversitypress.it/system/files/papers/DarkundeGhodechor2026.pdf#page=7), January 2026) subsequently asserted precisely this monotonicity for the entire same range, explicitly identifying it with the original conjecture.

We exhibit a negative derivative near the right endpoint for an admissible parameter. The reason is that the generalized sine has zero derivative at this endpoint, whereas the logarithm of the hyperbolic cosine has a strictly increasing derivative. Their logarithmic ratio then changes in the opposite direction to that proposed once the endpoint is sufficiently large.

## Definitions and endpoint calculation

Fix $p>1$. Define the inverse generalized sine on $[0,1]$ by


$$
a_p(u)=\int_0^u(1-v^p)^{-1/p}\,dv,
 \qquad
 b_p=a_p(1)=\frac{\pi_p}{2}
          =\frac{\pi}{p\sin(\pi/p)} .
$$


The integrable endpoint singularity has exponent $1/p<1$. Substituting $w=v^p$ and applying the beta integral and Euler's reflection formula gives the displayed value of $b_p$.

Let $S(x)=\sin_p x=a_p^{-1}(x)$ on $[0,b_p]$, and set


$$
C(x)=\cos_p x=(1-S(x)^p)^{1/p}.
$$


Thus $S(0)=0$, $S(b_p)=1$, and on $(0,b_p)$,


$$
S'(x)=C(x)>0,\qquad C'(x)=-S(x)^{p-1}C(x)^{2-p}.
$$


In particular, $C(x)\to0$ as $x\uparrow b_p$. The left derivative of $S$ at $b_p$ is zero by the mean value theorem.

For the hyperbolic functions, define


$$
d_p(u)=\int_0^u(1+v^p)^{-1/p}\,dv \quad(u\ge0),
 \qquad Y(x)=\sinh_p x=d_p^{-1}(x).
$$


Since the integrand is asymptotic to $1/v$ at infinity, $d_p$ is strictly increasing onto $[0,\infty)$, so $Y$ is defined there. Put


$$
K(x)=\cosh_p x=(1+Y(x)^p)^{1/p},\qquad
 T(x)=\tanh_p x=Y(x)/K(x),\qquad H(x)=\ln K(x).
$$


Differentiation on $x>0$ gives


$$
Y'=K,\quad K'=Y^{p-1}K^{2-p},\quad
 T'=1-T^p>0,\quad H'=T^{p-1}.
$$


Here $0<T(x)<1$ for $x>0$. Since $H(0)=0$ and $H'$ extends continuously by zero at $0$ and is strictly increasing, for every $b>0$,


$$
0<H(b)=\int_0^b H'(t)\,dt<bH'(b).
$$


Moreover,


$$
H''(x)=(p-1)T(x)^{p-2}(1-T(x)^p)>0\qquad(x>0).
$$



**Theorem.** For every $p>1$ with $b_p\ge e$, the function


$$
F_p(x)=\frac{\ln(x/\sin_p x)}{\ln\cosh_p x}
 \qquad(0<x\le b_p)
$$


is strictly decreasing on an interval immediately before $b_p$. In particular, the original conjecture and the 2026 affirmative assertion fail at $p=4/3$.

**Proof.** Write $b=b_p$ and $N(x)=\ln(x/S(x))$. On the interior,


$$
N'(x)=\frac{1}{x}-\frac{C(x)}{S(x)}.
$$


At the right endpoint $N(b)=\ln b$ and $\lim_{x\uparrow b}N'(x)=1/b$. Applying the quotient rule and taking this limit yields


$$
\lim_{x\uparrow b}F_p'(x)
 =\frac{H(b)/b-(\ln b)H'(b)}{H(b)^2}.
$$


If $b\ge e$, then the strict inequality for $H$ implies


$$
H(b)/b<H'(b)\le(\ln b)H'(b).
$$


Consequently the expression in the endpoint derivative formula is strictly negative. Thus there is $\delta>0$ such that $F_p'(x)<0$ for $b-\delta<x<b$, with $b-\delta>0$; the mean value theorem gives the claimed strict decrease on this interior interval.

For the explicit parameter $p=4/3$, the endpoint is


$$
b_{4/3}=\frac{\pi}{(4/3)\sin(3\pi/4)}
         =\frac{3\pi\sqrt2}{4}>3>e.
$$


The first inequality follows from $\pi>3$ and $\sqrt2>4/3$. The second follows from the power series for $e$, since $1/n!\le 2^{1-n}$ for $n\ge2$, with strict inequality for $n\ge3$. Thus the original range $1<p\le2$ contains an explicit counterexample.
$\square$

Since $b_p\to\infty$ as $p\downarrow1$, the sufficient obstruction $b_p\ge e$ holds throughout a nonempty interval of parameters near $1$. The theorem does not characterize the parameters for which $F_p$ is increasing.

## The subsequent affirmative proof

The theorem contradicts the statement of Darkunde and Ghodechor ([2026](https://drna.padovauniversitypress.it/system/files/papers/DarkundeGhodechor2026.pdf#page=7)), Theorem 4.1, p. 28. We can also identify the particular monotonicity failure in its proof.

Their Lemma 2.2, p. 24, asserts that


$$
G(x)=\frac{S(x)-xC(x)}{x}=\frac{S(x)}x-C(x)
$$


is strictly increasing for $1<p\le2$ and $0<x\le b_p$. In its proof, the derivative of the numerator $S-xC$ is given correctly as $xS^{p-1}C^{2-p}$, and is then asserted to be increasing. For $1<p<2$, this derivative is positive on the interior but tends to zero as $x\uparrow b_p$, so it cannot be increasing. More directly,


$$
G'(x)=\frac{C(x)}x-\frac{S(x)}{x^2}
       +S(x)^{p-1}C(x)^{2-p}
 \longrightarrow -\frac1{b_p^2}<0
 \qquad(x\uparrow b_p).
$$


Thus the claimed monotonicity of $G$ itself fails for every $1<p<2$.

The subsequent proof of Theorem 4.1 correctly starts from the derivative ratio


$$
R(x)=\frac{N'(x)}{H'(x)}
 =\frac{G(x)}{S(x)T(x)^{p-1}} .
$$


Monotonicity of positive numerator and denominator would not suffice to establish monotonicity of their quotient, even if the assertion about $G$ were true. In fact the required monotonicity of $R$ is false. For $1<p<2$,


$$
N''(x)=-\frac1{x^2}-\frac{C'(x)}{S(x)}
                  +\frac{C(x)^2}{S(x)^2}
 \longrightarrow-\frac{1}{b_p^2}.
$$


As $N'(x)\to1/b_p$, $H'(b_p)>0$, and $H''(b_p)>0$, we have


$$
\lim_{x\uparrow b_p}R'(x)
 =\frac{-H'(b_p)/b_p^2-H''(b_p)/b_p}{H'(b_p)^2}<0 .
$$


This directly contradicts the increasing derivative ratio used in the proposed application of the monotone l’Hôpital rule. It is an obstruction for every $1<p<2$, whereas the theorem proves the decrease of $F_p$ itself under the stated sufficient condition. No conclusion concerning the other theorems of the 2026 paper is made here.

## Related work and scope

The earlier 2015 report by Yin and Huang ([2015](https://rgmia.org/papers/v18/v18a29.pdf#page=5)), Theorem 3.9, concerns a related circular-only logarithmic ratio, with denominator $\ln((p+\cos_p x)/(p+1))$, not the mixed trigonometric–hyperbolic ratio in Conjecture 4.1. The 2019 survey by Yin, Huang, Wang and Lin ([2019](https://doi.org/10.7153/jmi-2019-13-58)), Section 7, lists several distinct open problems in this family. Deng, Peng and Zhong ([2025](https://doi.org/10.1007/s13398-025-01769-2)) answer the different sine–tangent inequality posed in 2014 by Yin, Huang and Qi ([2014](https://doi.org/10.12691/tjant-2-3-8)); Zhao ([2026](https://doi.org/10.1515/ms-2026-0304)) subsequently extends that result to two parameters. None of these statements supplies a negative answer to the mixed logarithmic-ratio question considered here.

The basic inverse-integral definitions, their differential identities, and the classical monotone differentiation principles are not new. The result here is the explicit endpoint obstruction to the 2018 question and to its identical affirmative assertion in 2026, together with the calculation identifying the supporting monotonicity failure. A scoped review of the related literature and current research registries found no earlier negative answer to the exact question, although some registry queries and full texts were unavailable. This is not a claim of absolute priority.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

A separate OpenAI Dot researcher independently reviewed the mathematical proof, the exact original question and the relevant published assertions, including the 2026 paper's Lemma 2.2 and Theorem 4.1. The review confirmed the result within its stated scope. It does not establish absolute priority.
