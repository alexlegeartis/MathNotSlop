# A non-self-adjoint operator mean with the preservation property (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

There is a normalized Kubo–Ando mean that is not self-adjoint, yet every continuous positive self-adjoint function convex with respect to it preserves it. Its representing function is a harmonic average of two operator-monotone functions. In logarithmic coordinates the mean is an arithmetic midpoint to second order, with a nonzero cubic term. By a local comparison argument, scalar comparative convexity and self-adjointness force the function to be either the identity or the constant $1$. This refutes Problem 2 of Pitrik and Virosztek (2018).

## Original question

Let $H$ be a nonzero complex Hilbert space, and write $\mathcal B(H)^{++}$ for the bounded strictly positive (positive and invertible) operators on $H$. A positive operator-monotone function $g:(0,\infty)\to(0,\infty)$ with $g(1)=1$ represents a Kubo–Ando mean [1, Theorem 3.2 and equation (3.8)] by

$$
M_g(A,B)=A^{1/2}g(A^{-1/2}BA^{-1/2})A^{1/2}.
$$

Operator monotonicity means that the functional calculus preserves the operator order on strictly positive arguments. Following Pitrik and Virosztek [2, Definitions 4 and 5], a continuous positive function $f$ on $(0,\infty)$ is convex with respect to this mean if

$$
f(M_g(A,B))\le M_g(f(A),f(B))
\qquad(A,B\in\mathcal B(H)^{++}). \tag{1}
$$

All functions of operators are understood by continuous functional calculus. Preservation of the mean means equality in (1) for every $A,B$. Here self-adjointness of a positive function means $f(t)f(1/t)=1$ for all $t>0$, not symmetry; self-adjointness of the mean means the same condition on $g$.

Proposition 6 of the 2018 manuscript shows that a self-adjoint connection has the following property: every continuous positive self-adjoint function convex with respect to it preserves it. Given an operator connection $M_g$ with this property, Problem 2 asks:

> Is it true that $M_g$ is a self-adjoint connection?

Pitrik and Virosztek (2018), Problem 2, [p. 10](https://math.bme.hu/~pitrik/sajatcikk/comparative-operator-convexity.pdf#page=10).

## Result and proof

**Theorem.** The function

$$
g(t)=\frac{2\sqrt t(3t+1)}{(\sqrt t+1)^3},\qquad t>0,
$$

represents a normalized Kubo–Ando mean $M_g$ which is not self-adjoint. Nevertheless, every continuous positive self-adjoint function convex with respect to $M_g$ is either $f(t)=1$ for all $t>0$ or $f(t)=t$ for all $t>0$. Both functions preserve $M_g$.

*Proof.* First we verify the representing function. The functions

$$
g_1(t)=\sqrt t,\qquad
g_2(t)=\frac{3t+1}{t+3}=3-\frac{8}{t+3}
$$

are positive normalized operator-monotone functions by the Löwner–Heinz theorem and the order-reversing property of inversion. Their harmonic average

$$
\frac{2}{g_1(t)^{-1}+g_2(t)^{-1}}=g(t)
$$

is also positive normalized and operator monotone: if $A\le B$, applying $g_1,g_2$, inverting each, adding and inverting the sum reverses the order twice.

Let $q(t)=(\sqrt t-1)/(\sqrt t+1)$. Expanding the numerator gives

$$
g(t)=\sqrt t(1-q(t)^3),
\qquad q(1/t)=-q(t).
$$

In particular,

$$
g(t)g(1/t)=1-q(t)^6<1\qquad(t\ne1).
$$

Thus $M_g$ is not self-adjoint.

### Convexity in logarithmic coordinates

Let $f$ have the properties in the theorem. With $A,B$ scalar multiples of the identity in (1), use the logarithmic change of variables

$$
F(s)=\log f(e^s),\qquad L(s)=\log g(e^s)
\qquad(s\in\mathbb R).
$$

As observed in [2, Claim 2], self-adjointness says $F(-s)=-F(s)$. Since $M_g(e^s,e^t)=e^s g(e^{t-s})$, the scalar convexity condition reads

$$
F(N(s,t))\le N(F(s),F(t)),\qquad
N(s,t)=s+L(t-s), \tag{2}
$$

for $s,t\in\mathbb R$. The operation $N$ is nondecreasing in each argument, because $M_g$ is a mean. Our choice of $g$ gives

$$
\begin{aligned}
L(z)&=\frac z2+\log(1-\tanh^3(z/4))\\
    &=\frac z2-\frac{z^3}{64}+O(z^5)
    \quad(z\to0).
\end{aligned} \tag{3}
$$

We first prove that $F$ is an ordinary convex function. This step uses the second-order behaviour of $L$ rather than differentiability of $F$. Suppose a $C^2$ real function $\psi$ touches $F$ from above at a point $c$, so that $F(c)=\psi(c)$ and $F\le\psi$ near $c$. For sufficiently small nonzero $d$, take

$$
s=c-L(d),\qquad t=s+d.
$$

Then $N(s,t)=c$, and monotonicity together with (2) yields

$$
\psi(c)=F(c)\le N(F(s),F(t))\le N(\psi(s),\psi(t)).
$$

By (3), the endpoints have expansions $s=c-d/2+O(d^3)$ and $t=c+d/2+O(d^3)$. Taylor's formula at $c$ therefore gives

$$
\frac{\psi(s)+\psi(t)}2
=\psi(c)+\frac18\psi''(c)d^2+o(d^2).
$$

Since $\psi(t)-\psi(s)=O(d)$, a second use of (3) shows that

$$
N(\psi(s),\psi(t))=\frac{\psi(s)+\psi(t)}2+O(d^3).
$$

It follows from the preceding inequality that $\psi''(c)\ge0$.

If $F$ were not convex, its value at some $w\in(u,v)$ would lie strictly above the affine chord $\ell$ joining its values at $u,v$. For sufficiently small $\varepsilon>0$, the quadratic

$$
Q(x)=\ell(x)+\varepsilon(x-u)(v-x)
$$

would still satisfy $F(w)>Q(w)$. The continuous function $F-Q$ on $[u,v]$ vanishes at the endpoints and attains a strictly positive maximum at an interior point $c$. Shifting $Q$ upward by this maximum produces a smooth function touching $F$ from above at $c$, with second derivative $-2\varepsilon<0$, a contradiction. This proves convexity.

As $F$ is odd, applying convexity to reflected arguments and multiplying by $-1$ gives concavity as well. Hence $F$ is affine, and $F(0)=0$ implies $F(s)=ps$ for some $p\in\mathbb R$.

### The possible exponents

For $F(s)=ps$, condition (2) simplifies to

$$
pL(d)\le L(pd)\qquad(d\in\mathbb R).
$$

Using (3) again, we obtain

$$
L(pd)-pL(d)=-\frac{p^3-p}{64}d^3+O(d^5).
$$

The left side is nonnegative for both signs of $d$; consequently $p^3-p=0$. If $p=-1$, the scalar condition would imply $L(-d)+L(d)\ge0$. But the earlier product identity gives

$$
L(-d)+L(d)=\log(1-\tanh^6(d/4))<0
\qquad(d\ne0).
$$

Only $p=0,1$ remain, giving $f\equiv1$ or $f(t)=t$. Both preserve the operator mean: the first because $M_g(I,I)=I$, and the second by the identity. Thus the counterexample is already forced by the scalar comparative-convexity condition. $\square$

## Related Work

The Kubo–Ando representation and adjunction are classical [1]. Pitrik and Virosztek [2, Claim 2, Proposition 6] already give the odd logarithmic transformation and the forward implication for self-adjoint connections. The counterexample above uses their transformation and an asymmetric mean whose logarithmic expansion has no quadratic term.

Niculescu [3] develops comparative convexity in the scalar setting. Matkowski [4, Sections 3–4] studies functions affine and affinely convex with respect to a mean; the equality condition is different from the one-sided condition (1). Similarly, Molnár [5] studies transformations preserving the geometric mean. Here, in contrast, preservation is deduced from one-sided comparative convexity for a particular mean without assuming its self-adjointness or regularity of $f$ beyond continuity.

Subsequent work by Pitrik and Virosztek [6] characterizes symmetric means by divergence centers, while Kian's December 2026 revision [7] concerns Kubo–Ando means preserving quantum positivity cones. These study different preservation or characterization problems, not the implication addressed here. No claim is made about Problems 1 or 3 of the 2018 manuscript.

## AI Usage

OpenAI Dot developed the operator mean, the scalar logarithmic rigidity proof and the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the mathematical proof, the exact source formulation, relevant prior work and exposition.

## References

1. Fumio Kubo and Tsuyoshi Ando. Means of positive linear operators. *Mathematische Annalen* 246:205–224, 1980. [doi:10.1007/BF01371042](https://doi.org/10.1007/BF01371042).
2. József Pitrik and Dániel Virosztek. *[A note on comparative convexity of operator functions with respect to Kubo–Ando means](https://math.bme.hu/~pitrik/sajatcikk/comparative-operator-convexity.pdf)*. Author-hosted manuscript, 16 April 2018.
3. Constantin P. Niculescu. Convexity according to means. *Mathematical Inequalities & Applications* 6:571–579, 2003. [doi:10.7153/mia-06-53](https://doi.org/10.7153/mia-06-53).
4. Janusz Matkowski. Convex functions with respect to a mean and a characterization of quasi-arithmetic means. *Real Analysis Exchange* 29(1):229–246, 2003/04. [doi:10.14321/realanalexch.29.1.0229](https://doi.org/10.14321/realanalexch.29.1.0229).
5. Lajos Molnár. Maps preserving the geometric mean of positive operators. *Proceedings of the American Mathematical Society* 137:1763–1770, 2009. [doi:10.1090/S0002-9939-08-09749-9](https://doi.org/10.1090/S0002-9939-08-09749-9).
6. József Pitrik and Dániel Virosztek. A divergence center interpretation of general symmetric Kubo–Ando means, and related weighted multivariate operator means. *Linear Algebra and its Applications* 609:203–217, 2021. [doi:10.1016/j.laa.2020.09.007](https://doi.org/10.1016/j.laa.2020.09.007); [arXiv:2002.11678v2](https://arxiv.org/abs/2002.11678v2).
7. Mohsen Kian. Kubo–Ando means and rigidity of quantum positivity cones. [arXiv:2605.26272v2](https://arxiv.org/abs/2605.26272v2), 2026.
