# Exact monotonicity ranges for an exponential comparison function (2004)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We determine the full real parameter range for monotonicity of the exponential comparison function posed by Qi. It is strictly increasing for nonpositive exponents and strictly decreasing precisely on an interval with left endpoint 2 and a uniquely characterized right endpoint approximately 2.223095828. At the latter endpoint the derivative vanishes at one point but strict monotonicity persists. The proof uses a strictly increasing hyperbolic ratio and a strictly convex function of the exponent.

## The question

In 2004 [Qi](https://rgmia.org/papers/v7n3/best-constant.pdf) proved that the function

$$
f_\alpha(x)=x^{-\alpha}-\frac{e^{-x}}{(1-e^{-x})^2},\qquad x>0,
$$

is strictly decreasing for $\alpha=2$. In [Remark 2, equation (16)](https://rgmia.org/papers/v7n3/best-constant.pdf#page=2), he asks:

> Find the range of $\alpha$ such that the function … is monotonic in $(0,\infty)$.

Here we determine both directions of monotonicity for all $\alpha\in\mathbb R$.

**Theorem.** The function $f_\alpha$ is strictly increasing exactly when $\alpha\le0$, and strictly decreasing exactly when $2\le\alpha\le\alpha_*$. The threshold $\alpha_*$ is the unique exponent $\alpha_*>2$ for which the system

$$
\begin{aligned}
\alpha_*+1&=\frac{x_*(\cosh x_*+2)}{\sinh x_*},\\
\frac{x_*^{\alpha_*+1}e^{-x_*}(1+e^{-x_*})}{(1-e^{-x_*})^3}&=\alpha_*
\end{aligned}
$$

has a positive solution $x_*$. This solution is unique, with $2<\alpha_*<3$. Numerically, $\alpha_*\approx2.223095828$ and $x_*\approx2.145250332$. At $\alpha=\alpha_*$ the derivative vanishes only at $x_*$. Outside the stated ranges, $f_\alpha$ is not monotonic even in the weak sense.

## Proof

Set

$$
h(x)=-\frac{d}{dx}\frac{e^{-x}}{(1-e^{-x})^2}
=\frac{e^{-x}(1+e^{-x})}{(1-e^{-x})^3}>0.
$$

Then $f_\alpha'(x)=h(x)-\alpha x^{-\alpha-1}$. In particular, $f_\alpha'>0$ for $\alpha\le0$. Since $h(x)\sim e^{-x}$ at infinity, for every $\alpha>0$ the derivative is negative for sufficiently large $x$. At zero, $h(x)\sim2x^{-3}$, so for $0<\alpha<2$ the derivative is positive near zero. Such a function cannot be monotonic.

For $\alpha\ge2$ write $H_\alpha(x)=x^{\alpha+1}h(x)$. The condition for decrease is $H_\alpha(x)\le\alpha$ for every $x>0$. Logarithmic differentiation gives

$$
\frac{d}{dx}\log H_\alpha(x)=\frac{\alpha+1-L(x)}{x},
\qquad L(x)=-\frac{xh'(x)}{h(x)}
=\frac{x(\cosh x+2)}{\sinh x}.
$$

The ratio $L$ is strictly increasing: differentiation yields

$$
\begin{aligned}
L'(x)\sinh^2 x
&=\tfrac12\sinh(2x)+2\sinh x-x(1+2\cosh x)\\
&=\sum_{n=2}^\infty\frac{4^n-4n}{(2n+1)!}x^{2n+1}>0.
\end{aligned}
$$

The power series also gives $L(x)=3+x^4/60+O(x^6)$ as $x\downarrow0$, while $L(x)\sim x$ at infinity.

For $\alpha=2$, it follows that $H_2$ strictly decreases from its limit $2$ at zero, and hence $f_2'<0$ everywhere, in agreement with Qi's theorem.

For each $\alpha>2$, there is a unique $x(\alpha)>0$ with $L(x(\alpha))=\alpha+1$. The logarithmic derivative of $H_\alpha$ is positive to its left and negative to its right, so $x(\alpha)$ is the unique maximizer. In addition

$$
x'(\alpha)=\frac{1}{L'(x(\alpha))}>0.
$$

Consider the logarithmic ratio at the maximum,

$$
G(\alpha)=\log H_\alpha(x(\alpha))-\log\alpha.
$$

The decrease criterion is $G(\alpha)\le0$. Differentiating, with the stationarity condition cancelling the terms involving the derivative of the maximizer, gives

$$
G'(\alpha)=\log x(\alpha)-\alpha^{-1},
\qquad
G''(\alpha)=\frac{1}{x(\alpha)L'(x(\alpha))}+\alpha^{-2}>0.
$$

As $\alpha\downarrow2$, $x(\alpha)\downarrow0$, and $\alpha-2=O(x(\alpha)^4)$. Thus $x(\alpha)^{\alpha-2}\to1$. Since $x^3h(x)\to2$ at zero, $G(2+)=0$. Moreover $G'(2+)=-\infty$, while $G'(\alpha)\to+\infty$ as $\alpha\to\infty$. The strict convexity of $G$ gives one minimum, strictly below zero, and then one zero $\alpha_*>2$, after which $G$ is positive. There is also a simple upper bound:

$$
G(3)\ge\log\frac{H_3(3)}3>0,\qquad
H_3(3)>81e^{-3}>3
$$

using $e<3$. Therefore $\alpha_*<3$. The defining equations of the theorem express $L(x(\alpha_*))=\alpha_*+1$ and $G(\alpha_*)=0$, so they specify exactly one pair.

For $2<\alpha<\alpha_*$ the derivative is everywhere negative. At $\alpha_*$ it is nonpositive, with equality only at $x_*=x(\alpha_*)$ by the uniqueness of the maximum of $H_{\alpha_*}$. Integrating the continuous derivative over any nondegenerate interval shows strict decrease even at this endpoint. For $\alpha>\alpha_*$ the derivative is positive at the maximizer and negative for sufficiently large $x$, so monotonicity fails. This finishes the classification. ∎

## Related work

Qi's original Theorem 1 already treats the exponent $\alpha=2$, including the associated sharp bounds in Corollary 1. [Liu, Li, Guo and Qi (2008)](https://doi.org/10.1080/00207390801986841) revisited that exponent and other functions; their Theorems 1 and 3 are described in detail by [Guo, Liu and Qi (2008), Section 1](https://www.kci.go.kr/kciportal/landing/article.kci?arti_id=ART001293085), where the variable parameter is instead an exponential shift in $t/(e^{at}-e^{(a-1)t})$. The fixed-exponent inequality also has a short proof from Lazarević's inequality, given by [Zhang, Guo and Qi (2009)](https://www.researchgate.net/publication/251443180_A_Concise_proof_for_properties_of_three_functions_involving_the_exponential_function). These results concern the known exponent or different families. The present classification identifies the exact interval of permissible powers, including its noninteger endpoint.

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.

## References

See [refs.bib](refs.bib).
