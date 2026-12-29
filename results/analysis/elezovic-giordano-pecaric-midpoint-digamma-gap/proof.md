# Failure of monotonicity and convexity for the midpoint digamma gap (2000)

Alexey Kravatskiy

Research led by OpenAI Dot

29 December 2026

## Abstract

The difference between the exponential of the digamma function at the midpoint of two shifts and the corresponding Wallis power function need not be decreasing or convex. For every shift difference in $(0,1)$ this gap increases near the left endpoint of its domain, and for shift differences in $(1/2,1)$ it is strictly concave there. This gives a counterexample to a conjecture of Elezović, Giordano, and Pečarić and its strengthening to complete monotonicity.

## The question

Write $\psi=\Gamma'/\Gamma$ for the digamma function. For $0<s<t$, define the additive gap

$$
G_{s,t}(x)=\exp\!\left(\psi\!\left(x+\frac{s+t}{2}\right)\right)
-\left(\frac{\Gamma(x+t)}{\Gamma(x+s)}\right)^{1/(t-s)},
\qquad x>-s.
\tag{1}
$$

Elezović, Giordano, and Pečarić ask in [Open Problem 1, equation (30), p. 251](https://files.ele-math.com/articles/mia-03-26.pdf#page=13) whether this function

> is convex and decreasing.

Qi, Guo, and Chen subsequently ask whether the same function is completely monotone ([2005 report, equation (26) and Open Problem 1](https://vuir.vu.edu.au/17427/1/notes-best.pdf#page=10); [2006 journal version](https://doi.org/10.7153/mia-09-41)). A smooth function $g$ is completely monotone on an interval if $(-1)^j g^{(j)}\ge0$ for every nonnegative integer $j$. In particular, its first derivative is nonpositive.

### Theorem

Let $d=t-s$ and $u=x+s$.
If $0<d<1$, then $G_{s,t}'(x)>0$ for all sufficiently small positive $u$.
If $1/2<d<1$, then $G_{s,t}''(x)<0$ for all sufficiently small positive $u$.
In particular, there are $0<s<t<1$ for which both strict inequalities hold on a nonempty interval of positive $x$. Both conjectures are therefore false.

## Proof

Put $r=1/d$. By the gamma recurrence, the Wallis power in (1) is

$$
\left(\frac{\Gamma(u+d)}{\Gamma(u)}\right)^r
=u^r A(u),\qquad
A(u)=\left(\frac{\Gamma(u+d)}{\Gamma(1+u)}\right)^r .
$$

Since the ratio defining $A$ is positive and real analytic near zero, so is $A$, and $A(0)=\Gamma(d)^r>0$.
The function $B(u)=\exp(\psi(u+d/2))$ is also real analytic near zero.
Its derivative at zero is

$$
B'(0)=B(0)\psi'(d/2)>0,
\qquad
\psi'(v)=\sum_{k=0}^{\infty}\frac{1}{(v+k)^2},\quad v>0.
$$

For $r>1$, differentiating $u^r A(u)$ gives

$$
r u^{r-1}A(u)+u^r A'(u)\longrightarrow0
\qquad (u\downarrow0).
$$

Consequently $G_{s,t}'(x)$ tends to $B'(0)>0$ as $u\downarrow0$.
For $1<r<2$, the second derivative of the Wallis power is

$$
r(r-1)u^{r-2}A(u)+2ru^{r-1}A'(u)+u^r A''(u).
$$

Its first term tends to positive infinity, while the last two tend to zero. As $B''$ stays bounded, $G_{s,t}''(x)$ tends to negative infinity.

To obtain a counterexample even with positive $x$ and shifts strictly below one, fix $d=3/4$.
Choose $0<\delta\le1/4$ such that both strict derivative inequalities hold for $0<u<\delta$.
Set $s=\delta/4$ and $t=s+3/4$.
Then $0<s<t<1$ and both inequalities hold for every $0<x<\delta/2$.
This completes the proof.

## Related work

Theorem 5 of [Elezović, Giordano, and Pečarić (2000)](https://doi.org/10.7153/mia-03-26) proves complete monotonicity of the logarithmic gap,

$$
\psi\!\left(x+\frac{s+t}{2}\right)
-\frac{1}{t-s}\log\frac{\Gamma(x+t)}{\Gamma(x+s)}.
$$

The logarithmic result and the positivity of the additive gap (1) are consistent with the counterexample. Proposition 4 of [Qi, Guo, and Chen (2005)](https://vuir.vu.edu.au/17427/), also published in [2006](https://doi.org/10.7153/mia-09-41), restates this known logarithmic comparison and its inequality. The later work of [Chen, Elezović, and Vukšić (2013)](https://doi.org/10.7153/jca-02-13) develops asymptotic expansions of the Wallis power and digamma exponential at infinity, whereas the argument here uses the singular behavior at the opposite endpoint. The continued fractions and spectral measures studied by [Elezović (2026)](https://arxiv.org/abs/2612.10745v1) are likewise distinct from the derivative signs of the additive gap.
The separate scaled inequality in Open Problem 2 of Elezović, Giordano, and Pečarić (2000) is not addressed here.

## AI Usage

OpenAI Dot identified the problem, developed the proof, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent checked the source statement, the proof and relevant literature.
