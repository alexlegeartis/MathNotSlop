# Kirchhoff nonuniqueness with distinct eigenspaces (2008)

Note 1895. Alexey Kravatskiy. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

## Abstract

We construct two distinct local analytic solutions of a strictly hyperbolic Kirchhoff equation with the same initial data, already in dimension two, where the initial vectors are eigenvectors with distinct eigenvalues. This answers Open Problem 4.1 of Ghisi and Gobbino (2008) negatively. In dimension four we obtain nonuniqueness with neither initial vector an eigenvector and with a positive bounded coefficient that is globally $\alpha$-Hölder for any prescribed $0<\alpha<1$.

For a nonnegative self-adjoint operator $A$ on a real Hilbert space, the abstract Kirchhoff equation and initial conditions are

$$
z''(t)+m(\|A^{1/2}z(t)\|^2)Az(t)=0,
 \qquad z(0)=a,\quad z'(0)=b.
$$

We work in the strictly hyperbolic case, where $m$ is positive and bounded below away from zero. Ghisi and Gobbino [5, Theorem 2.1, arXiv v1, p. 4] establish local uniqueness under weighted Gevrey regularity assumptions and the nondegeneracy condition

$$
|\langle Aa,b\rangle|
 +\big|\|A^{1/2}b\|^2-m(\|A^{1/2}a\|^2)\|Aa\|^2\big|>0.
 \tag{N}
$$

They ask what happens when (N) is omitted:

> If two distinct local solutions with the same initial data satisfy the remaining hypotheses of Theorem 2.1, must the initial vectors be eigenvectors of $A$ relative to the same eigenvalue?
>
> [Ghisi and Gobbino, Open Problem 4.1, printed p. 14 (2008), paraphrased](https://arxiv.org/pdf/0807.1411v1#page=16).

They explicitly ask the question even for $H=\mathbb R^2$. The same question appears in their 2009 survey [4, Open Problem 4, arXiv v1, p. 17] and the journal version [5, Open Problem 4.1, p. 1314]. We construct two trajectories by prescribing different time-dependent coefficients, then arrange that they are both governed by a single function $m$ of their elastic energies.

**Theorem 1**. *There exist a positive diagonal operator $A$ on $\mathbb R^2$, nonzero initial vectors $a,b$ belonging to different eigenspaces, and a bounded coefficient $m\ge1$ on $[0,\infty)$ that is globally $1/3$-Hölder, such that the Kirchhoff initial value problem admits two analytic solutions on a common interval $[0,T]$, differing at every $t>0$. Both terms in (N) vanish.*

*For every $0<\alpha<1$ there is such an example on $\mathbb R^4$ with globally $\alpha$-Hölder coefficient and with neither $a$ nor $b$ an eigenvector. The remaining hypotheses of Ghisi and Gobbino's uniqueness theorem hold in both examples.*

*Proof.* *Creating a departure.* Let $A$ have positive diagonal entries $\lambda_i$, and write

$$
S_z(t)=\sum_i\lambda_i z_i(t)^2=\|A^{1/2}z(t)\|^2.
$$

Fix common initial vectors $a,b$ and an integer $k\ge1$. Compare the harmonic solution $v$ and a departing solution $u$:

$$
v''+Av=0,\qquad u''+(1+t^k)Au=0,
 \qquad (v(0),v'(0))=(u(0),u'(0))=(a,b).
$$

Both are analytic by the standard linear analytic initial-value theorem [2, Section 7.2, Theorem 7.4, p. 66], applied in each scalar coordinate. Since the coefficients are polynomials, these solutions exist analytically on an interval containing $[-1/2,1/2]$. We will reconstruct the prescribed time-dependent coefficient of $u$ from $S_u$.

We use the elementary fact that if $f(0)=0$, $f$ is continuously differentiable near zero, and $f'(t)/t^j\to L$ as $t\downarrow0$, for an integer $j\ge0$, then

$$
\frac{f(t)}{t^{j+1}}\longrightarrow\frac{L}{j+1}.
$$

Indeed, Cauchy's mean value theorem applied on $[0,t]$ to $f$ and $s\mapsto s^{j+1}$ gives the ratio $f'(x)/((j+1)x^j)$ for some $x\in(0,t)$, and $x\to0$.

Apply this fact in each coordinate of eigenvalue $\lambda$ to $w=u-v$ and $w'=u'-v'$. Their values at zero vanish, and

$$
w''=-\lambda(w+t^k u).
$$

We claim that $w/t^j$ and $w'/t^j$ both tend to zero for every integer $0\le j\le k$. The case $j=0$ follows by continuity. If the claim holds for $j<k$, the displayed equation gives $w''/t^j\to0$, since $t^{k-j}u\to0$. Applying the fact to $w$ and $w'$ establishes the next two zero limits. At $j=k$, instead $w''/t^k\to-\lambda a$, where here $a$ denotes that coordinate of the initial vector. Hence

$$
\frac{w'}{t^{k+1}}\longrightarrow-\frac{\lambda a}{k+1},\qquad
 \frac{w}{t^{k+1}}\longrightarrow0,\qquad
 \frac{w}{t^{k+2}}\longrightarrow-\frac{\lambda a}{(k+1)(k+2)}.
$$

Consequently,

$$
\frac{S'_u(t)-S'_v(t)}{t^{k+1}}
 \longrightarrow-\frac{2\|Aa\|^2}{k+1}. \tag{1}
$$

Indeed, the derivative difference in each coordinate equals $2\lambda_i[(u_i-v_i)u_i'+v_i(u_i'-v_i')]$. The zero limits, the limit of $w'$ and the common initial data give (1) upon summation.

*A common autonomous coefficient.* Suppose that $S_v(t)\ge S_v(0)=S_u(0)$ near zero, that $S'_v(t)/t^{k+1}\to0$, and that $Aa\ne0$. By (1) the limit of $S'_u(t)/t^{k+1}$ is strictly negative. Choose $0<T<1/2$ sufficiently small and $c>0$ so that $S'_u(t)\le-ct^{k+1}$ for $0<t<T$. The mean value theorem gives strict decrease of $S_u$ throughout $[0,T]$. Thus $S_u$ has a continuous inverse $r$ on its image $[S_u(T),S_u(0)]$. Extend $r$ to the real line by clamping its argument to that interval, and define

$$
m(s)=1+r(s)^k.
$$

Then $1\le m\le1+T^k$, $m(S_u(t))=1+t^k$, and $m(S_v(t))=1$ for $0\le t\le T$. Restricting $m$ to nonnegative arguments, both analytic functions solve the same autonomous Kirchhoff equation on $[0,T]$ and they are distinct for every $t\in(0,T]$, since $S_u(t)<S_u(0)\le S_v(t)$.

Ghisi and Gobbino used this inverse-energy reconstruction, with constant extension of $m$, to construct solutions with derivative loss [3, Section 4.4, arXiv v1, pp. 24--25; journal pp. 637--638]; see also [4, p. 99]. Their inverse is Lipschitz because the elastic derivative is bounded away from zero. Here the two elastic ranges separate immediately, and the vanishing derivative at the common endpoint requires a different regularity estimate.

Set $\beta=k/(k+2)$. For $0\le\tau<t\le T$, the monotonicity of $S_u(t)+ct^{k+2}/(k+2)$ gives

$$
S_u(\tau)-S_u(t)\ge\frac{c}{k+2}(t^{k+2}-\tau^{k+2}).
$$

Subadditivity of the power $\beta\in(0,1)$ on nonnegative numbers gives

$$
t^k-\tau^k\le(t^{k+2}-\tau^{k+2})^\beta.
$$

Since projection onto an interval is nonexpansive, for all real $s,s'$

$$
|m(s)-m(s')|
 \le\left(\frac{k+2}{c}\right)^\beta |s-s'|^\beta. \tag{2}
$$

In particular $m$ is continuous.

*The two-dimensional example.* Take

$$
A=\operatorname{diag}(4,1),\qquad a=(1,0),\qquad b=(0,4),
 \qquad k=1.
$$

The harmonic solution is $v=(\cos(2t),4\sin t)$. The identity $\cos(2t)=1-2\sin^2 t$ yields $S_v=4+16\sin^4t$, so $S_v\ge4$ and $S'_v/t^2\to0$ by $\sin t/t\to1$. Moreover $\|Aa\|^2=16$, so the limiting derivative in (1) is $-16$, and (2) gives a global $1/3$-Hölder coefficient. The nonzero data satisfy $Aa=4a$ and $Ab=b$, and cannot lie in the same eigenspace.

*The four-dimensional example.* Take

$$
A=\operatorname{diag}(1,1,4,4),\qquad
 a=(1,0,1,0),\qquad b=(0,1,0,2).
$$

The harmonic solution $v=(\cos t,\sin t,\cos 2t,\sin 2t)$ has $S_v=5$ identically, whereas $\|Aa\|^2=17$. Thus the construction applies to each integer $k\ge1$. Neither $a$ nor $b$ is an eigenvector, since each has nonzero coordinates at both distinct eigenvalues. Given $0<\alpha<1$, choose $k$ so that $\beta=k/(k+2)\ge\alpha$. The bounded globally $\beta$-Hölder function is globally $\alpha$-Hölder: for gaps at most $1$ use $\beta\ge\alpha$, and for larger gaps use the finite range of $m$.

*Verification of the source hypotheses.* In both examples $\langle Aa,b\rangle=0$ and $\|A^{1/2}b\|^2=\|Aa\|^2$, equal to $16$ and $17$ respectively. Also $m(S_a)=1$, where $S_a=\|A^{1/2}a\|^2$. Thus the two terms in (N) vanish. This is precisely the omitted condition (2.7) in the 2008 preprint, (2.8) in the journal paper, or (3.2) in the 2009 survey.

All the relevant Gevrey spaces in these finite-dimensional examples are the whole Euclidean space, with weighted norms. Indeed, writing the operator eigenvalues as $\lambda_i=\nu_i^2$, their squared norms are

$$
\|x\|^2+\sum_i\nu_i^{4\gamma}|x_i|^2
                 \exp(r\varphi(\nu_i))
$$

for the fixed parameters $r>0$ and $\gamma\ge0$. Every coordinate of each branch is analytic near $[0,T]$, so the solutions are smooth in these norms; one may take $r_0=2$ and $r(t)=1$ constant. In particular the data have the $3/2,1$ regularity of Theorem 2.1 and the solutions the required $C^2,C^1,C^0$ regularities with weights $1/2,1,3/2$, respectively.

For the modulus choose $\omega(s)=s^\alpha$ and $\varphi(s)=1+s$ on $[0,\infty)$, with $\alpha=1/3$ for the two-dimensional example. This modulus is continuous, increasing and subadditive, and the coefficient $m$ is $\omega$-continuous by (2) or its downgrade. Moreover

$$
\sigma\omega(1/\sigma)=\sigma^{1-\alpha}\le1+\sigma=\varphi(\sigma)
 \qquad(\sigma>0).
$$

This is the strictly hyperbolic compatibility condition (2.3) in the 2008 preprint, not the weakly hyperbolic condition (2.4). Since $m\ge1$, strict hyperbolicity holds. All remaining hypotheses are satisfied, proving both assertions. ◻

## Related work and scope

As explained by Ghisi and Gobbino [5, Section 1, pp. 1301--1302] and [4, Section 3, p. 100], the earlier examples of Arosio and Spagnolo [1] treat one dimension or a common eigenspace. The latter characterization allows nonuniqueness when both terms in (N) vanish and a further integrability condition holds; we use Ghisi and Gobbino's account of that work. The inverse-coefficient idea itself appears in the earlier derivative-loss construction of Ghisi and Gobbino, as credited above. Our two branches share initial data but have disjoint elastic ranges for positive time. This permits an autonomous reconstruction with different initial eigenspaces, or data not lying in any eigenspace. The question concerns local solution uniqueness; it is not Open Problem 4.2 (trajectory uniqueness) or the separate lower-regularity problems.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/8f67c28ca89bca145e91f13b54b7746354d8dc7b/results/analysis/ghisi-gobbino-kirchhoff-distinct-eigenspace-nonuniqueness/lean) verifies the scalar departure limits, the inverse and Hölder estimates, the two explicit examples for every stated exponent, and the actual finite-dimensional Hilbert-space semantics, including the operator, its square root, analytic branches and weighted Gevrey norms. It takes one established result as an explicit input: the analytic linear scalar initial-value theorem with polynomial coefficients [2, Theorem 7.4], giving solutions in a neighborhood of the prescribed initial point with the Taylor series valid over the coefficient radius. No nonlinear existence or departure estimate is assumed.

Mathlib already has [local differentiable ODE existence for a continuously differentiable vector field](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/ODE/ExistUnique.lean#L157); this is a related ingredient (one may adjoin time to the state), not the analytic polynomial IVP statement used here, nor an imported proof of it. The verification concerns the stated finite-dimensional constructions, not a separate infinite-dimensional embedding.

## AI Usage

OpenAI Dot developed the two-trajectory construction, wrote the mathematical argument and prepared the Lean formalization.

## AI Reviewers

A separate AI reviewer checked the source question, both examples, the explicit classical input, and independently replayed the Lean modules. This is AI verification, not human peer review.

## Revision history

The present revision uses exact primitive power limits instead of higher-order Taylor remainder comparisons, and provides the full finite-dimensional formal verification. The two examples and Hölder conclusions are unchanged. The earliest verified statement of the question is the 2008 preprint; the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/46986c1746c8a2cfc73fdbbce953ce3bfc51a689/results/analysis/ghisi-gobbino-kirchhoff-distinct-eigenspace-nonuniqueness/note.pdf) cited the 2009 survey, where the authors restate the question.

## References

[1] Alberto Arosio and Sergio Spagnolo. Global solutions to the Cauchy problem for a nonlinear hyperbolic equation. In Haim Brezis and Jacques-Louis Lions, eds., *Nonlinear Partial Differential Equations and Their Applications, Collège de France Seminar, Volume VI*, Research Notes in Mathematics 109, pp. 1–26. Pitman, 1984.

[2] José Figueroa-O’Farrill. [Ordinary Differential Equations](https://www.maths.ed.ac.uk/~jmf/Teaching/Lectures/ODENotes.pdf). Lecture notes, University of Edinburgh, 2002.

[3] Marina Ghisi and Massimo Gobbino. Derivative loss for Kirchhoff equations with non-Lipschitz nonlinear term. *Annali della Scuola Normale Superiore di Pisa, Classe di Scienze* 8(4):613–646, 2009. [DOI](https://doi.org/10.2422/2036-2145.2009.4.01), [arXiv:0805.0244v1](https://arxiv.org/abs/0805.0244v1)

[4] Marina Ghisi and Massimo Gobbino. Kirchhoff equations in generalized Gevrey spaces: local existence, global existence, uniqueness. *Rendiconti dell’Istituto di Matematica dell’Università di Trieste* 42(Suppl.):89–110, 2010. [arXiv:0912.3690v1](https://arxiv.org/abs/0912.3690v1)

[5] Marina Ghisi and Massimo Gobbino. A uniqueness result for Kirchhoff equations with non-Lipschitz nonlinear term. *Advances in Mathematics* 223(4):1299–1315, 2010. [DOI](https://doi.org/10.1016/j.aim.2009.09.017), [arXiv:0807.1411v1](https://arxiv.org/abs/0807.1411v1)
