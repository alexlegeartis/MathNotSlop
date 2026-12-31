# Singleton Clarke distance subdifferentials without convexity (2013)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 27 December 2026; revised 31 December 2026.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 1886.

## Abstract

We answer negatively a question of Jourani, Thibault and Zagrodny (2013). The squared distance to an ellipsoid boundary defined by a uniformly positive bounded self-adjoint operator on a nonzero real Hilbert space has singleton Clarke subdifferentials everywhere exactly when the top spectral value is not an eigenvalue. This yields bounded, norm-closed, real-analytic nonconvex examples. We also identify precisely the points without a nearest point in the example family.

Jourani, Thibault and Zagrodny [5, Corollary 4.4(a)] proved that the squared distance to a nonempty closed convex set in a normed space with uniformly Gâteaux differentiable norm has singleton Clarke subdifferentials everywhere. They then posed the converse.

> If a nonempty closed subset $S$ of a Banach space with uniformly Gâteaux differentiable norm satisfies $\partial_C d_S^2(x)$ singleton for every $x$, must $S$ be convex? [Jourani, Thibault and Zagrodny, p. 45 of the December 2013 proof version, after Corollary 4.6](https://jourani.perso.math.cnrs.fr/JFA-JTZ.pdf#page=45) [5] (paraphrased).

Their Corollary 4.7(a),(c) gives positive results in Hilbert space under weak closedness or the existence of nearest points everywhere, respectively. Neither extra hypothesis is present in the question. Our examples have neither property.

**Theorem 1.**

Let $H$ be a nonzero real Hilbert space and $A$ a bounded self-adjoint operator with $0<cI\le A\le MI$, where $M=\|A\|$. For the ellipsoid boundary $S=\{x:\langle Ax,x\rangle=1\}$, the Clarke subdifferential of $d_S^2$ is a singleton at every point if and only if $M$ is not an eigenvalue of $A$.

*Proof.* Write

$$
q(x)=\|x\|^2,\quad Q(x)=\langle Ax,x\rangle,\quad K=\{Q\le1\},\quad B=I-A/M.
$$

For any positive self-adjoint operator $T$ its quadratic form satisfies the Cauchy--Schwarz inequality, by nonnegativity on $x+ty$ for all real $t$. In particular $\langle Tx,x\rangle=0$ implies $Tx=0$. Moreover

$$
\langle Ty,y\rangle\ge 2\langle Tx,y\rangle-\langle Tx,x\rangle
$$

by positivity on $y-x$. This shows that the forms of $A$ and $B$ are weakly lower semicontinuous. With $I_U$ the function equal to zero on $U$ and $+\infty$ outside $U$, define

$$
f=q+I_S,\qquad F=1/M+\langle Bx,x\rangle+I_K.
$$

The function $F$ is convex, weakly lower semicontinuous, and $F\le f$, with equality on $S$. The set $K$ is convex, weakly closed, and contained in the ball of radius $1/\sqrt c$ by the lower bound on $A$. We have $M\ge c>0$.

Suppose $M$ is not an eigenvalue of $A$. Then $B$ is injective, so its quadratic form is positive on nonzero vectors; hence $F$ is strictly convex on $K$.

The key point is that the values of $F$ in the interior of $K$ arise as weak limits of boundary values of $f$. Choose unit vectors $u_n$ with $Q(u_n)\to M$. These exist because the supremum $m$ of $Q$ on unit vectors equals $\|A\|$: the positive-form Cauchy--Schwarz inequality gives $|\langle Ax,y\rangle|\le m\|x\|\|y\|$. Thus $\|A\|\le m$ and the reverse inequality is immediate. The quadratic forms of $B$ at $u_n$ tend to zero. Every weak cluster point of this sequence must therefore lie in $\ker B=\{0\}$. By weak sequential compactness of bounded sequences in a Hilbert space [2, Theorem 3.18, pp. 69--70], we obtain $u_n\rightharpoonup0$: otherwise some inner product would stay bounded away from its limit on a subsequence, which has a further weakly convergent subsequence.

Fix $x\in K$. Put $P_n=Q(u_n)>0$ and $C_n=\langle Ax,u_n\rangle$, and let

$$
t_n=\frac{\sqrt{C_n^2+P_n(1-Q(x))}-C_n}{P_n},\qquad s_n=x+t_nu_n.
$$

Then $Q(s_n)=1$, so $s_n\in S$. As $P_n\to M$ and $C_n\to0$, we have

$$
t_n\to\sqrt{(1-Q(x))/M},\qquad s_n\rightharpoonup x,
$$

and by expanding the norm,

$$
q(s_n)\to q(x)+(1-Q(x))/M=F(x).
$$

This is the desired weak recovery, including boundary points.

For any $p\in H$ write $f^*(p)=\sup_{y\in S}(\langle p,y\rangle-q(y))$ and $F^*(p)=\sup_{y\in K}(\langle p,y\rangle-F(y))$. Taking the above limits shows $\langle p,x\rangle-F(x)\le f^*(p)$ for every $x\in K$. Hence $F^*=f^*$; the opposite inequality follows from $F\le f$. The classical Asplund identity, [1], in this normalization follows by expanding the squared distance:

$$
d_S^2(x)=q(x)-f^*(2x)=q(x)-F^*(2x).                       \tag{1}
$$

Denote the unique maximizer of $J_p(y)=\langle p,y\rangle-F(y)$ on $K$ by $z_p$. Existence follows by extracting a weakly convergent subsequence of a maximizing sequence in $K$ and using weak upper semicontinuity of $J_p$. Strict convexity of $F$ gives uniqueness. The function $F^*$ is finite and Lipschitz since $K$ is bounded.

For $y\in K$ the quadratic gap controls the difference of the maximized objective:

$$
\langle B(y-z_p),y-z_p\rangle\le J_p(z_p)-J_p(y).           \tag{2}
$$

Indeed, evaluating at $(1-h)z_p+hy\in K$ for $0<h<1$ and using maximality gives $h[J_p(y)-J_p(z_p)]+h(1-h)\langle B(y-z_p),y-z_p\rangle\le0$. Divide by $h$ and let $h\downarrow0$. If $p_n\to p$, then

$$
0\le J_p(z_p)-J_p(z_{p_n})\le2c^{-1/2}\|p_n-p\|,
$$

since $z_{p_n}$ maximizes $J_{p_n}$ and both points have norm at most $c^{-1/2}$. By (2), the form of $B$ at the bounded differences $z_{p_n}-z_p$ tends to zero. The same weak compactness and injectivity argument as for $u_n$ gives $z_{p_n}\rightharpoonup z_p$.

For a fixed direction $v$ and any $p_n\to p$, $h_n\downarrow0$, maximality at the two arguments gives

$$
\langle v,z_{p_n}\rangle\le
 \frac{F^*(p_n+h_nv)-F^*(p_n)}{h_n}
 \le\langle v,z_{p_n+h_nv}\rangle.
$$

The extremes both tend to $\langle v,z_p\rangle$. Formula (1) now shows that the moving-base directional quotients of $d_S^2$ at $x$ tend to $\langle 2x-2z_{2x},v\rangle$. For a locally Lipschitz function $D$, the Clarke generalized derivative $D^\circ(x;v)$ is the upper limit of these quotients as the base approaches $x$ and the positive step length goes to zero; its Clarke subdifferential consists of those continuous linear functionals whose directional evaluations are bounded by $D^\circ(x;v)$ for all $v$. The squared distance is locally Lipschitz, since $d_S$ is 1-Lipschitz. Identifying continuous linear functionals with vectors in $H$, we conclude that

$$
\partial_C d_S^2(x)=\{2x-2z_{2x}\},                       \tag{3}
$$

by applying the defining inequalities to both signs of $v$.

Conversely suppose $Au=Mu$ for a unit vector $u$, and put $a=u/\sqrt M$. Then $\pm a\in S$ and $d_S^2(0)=1/M$ by the upper bound on $A$. For $0<h<1$, $d_S^2(\pm ha)\le (1-h)^2/M$. Use the moving bases $-ha$ and $ha$, respectively, to bound the quotients in directions $a$ and $-a$:

$$
(d_S^2)^\circ(0;a)\ge2/M,\qquad (d_S^2)^\circ(0;-a)\ge2/M.
$$

The Clarke generalized derivative is the support function of the Clarke subdifferential for a locally Lipschitz function [3, Proposition 2.1.2(b)]; see also the Hilbert-space formulation in [6, Definition 2.2, Proposition 2.2(b)]. If this subdifferential at zero were a singleton $\{g\}$, the two inequalities would require both $\langle g,a\rangle$ and $-\langle g,a\rangle$ to be positive. This is impossible. □

## The counterexample and its metric projection

On the real Hilbert space $\ell^2(\mathbb N)$, with $\mathbb N=\{0,1,\ldots\}$, take the diagonal operator

$$
Ae_n=\left(1-\frac1{n+2}\right)e_n.
$$

This is bounded and self-adjoint with $\tfrac12 I\le A\le I$, norm one, and no eigenvalue one. Its ellipsoid boundary $S$ is nonempty, bounded, norm-closed, and centrally symmetric without containing zero, hence nonconvex. It is a real-analytic hypersurface. Indeed, at $x\in S$ the derivative of $Q$ is $h\mapsto2\langle Ax,h\rangle$ and is nonzero (its value on $x$ is 2). In the splitting $H=\ker DQ(x)\oplus\mathbb R x$, a local analytic chart at $x$ is

$$
h\longmapsto h+\sqrt{1-Q(h)}\,x,\qquad h\in\ker DQ(x),\quad \|h\|\text{ small}.
$$

The cross term vanishes, and the inverse is the continuous linear projection onto $\ker DQ(x)$. The scaled basis vectors $e_n/\sqrt{Q(e_n)}$ belong to $S$ and tend weakly to zero, so $S$ is not weakly closed. We have $d_S(0)=1$, but $Q(y)<\|y\|^2$ for every nonzero $y$, so the distance is not attained at zero.

Every real Hilbert norm is uniformly Gâteaux differentiable: for $\|u\|=1$ and fixed $v$,

$$
\frac{\|u+hv\|-1}{h}=
 \frac{2\langle u,v\rangle+h\|v\|^2}{\|u+hv\|+1}
 \longrightarrow\langle u,v\rangle
$$

uniformly over the unit sphere, by the reverse triangle inequality. Thus the counterexample meets the norm assumption in the original question.

For the general spectral case with $M$ not an eigenvalue, we can also determine the metric projection domain: the set of points having no nearest point is precisely

$$
B(\operatorname{int}K),\qquad B=I-A/M.
$$

Indeed, a nearest point to $x$ is a maximizer of $J_{2x}$ restricted to $S$, because $F=q$ there. By (1) and uniqueness on $K$, it must equal $z_{2x}$; conversely this point is a nearest point if it lies on $S$. Also $\operatorname{int}K=\{Q<1\}$, by continuity and outward dilation of any boundary point. The maximizer is interior exactly when $x=Bz_{2x}$ and $z_{2x}\in\operatorname{int}K$, by the first-order condition. Conversely, for $y\in\operatorname{int}K$ and $x=By$, the positive quadratic gap identity $J_{2x}(y)-J_{2x}(z)=\langle B(z-y),z-y\rangle$ for $z\in K$ shows that $y=z_{2x}$. Hence the nearest point exists exactly outside $B(\operatorname{int}K)$ and is unique wherever it exists.

## Related work and scope

Asplund [1] introduced the distance-conjugate method, also used in the original question's source [5, proof of Corollary 4.7(d)]. Fitzpatrick [4, Example 5.1, pp. 308--309] constructed a closed set of scaled basis vectors in $\ell^2$ whose distance function is Gâteaux differentiable at zero and other points without nearest points; his Example 5.4 gives a Fréchet differentiable distance on an open region without nearest points in a renormed Banach space. Strömberg [7, Example 5] rederives the scaled-basis example, and his Example 3 establishes everywhere Gâteaux differentiability of a Moreau envelope for a real-valued function rather than an indicator of a set. Our construction instead obtains the singleton property at every point for the squared distance to a nonconvex closed set and gives a necessary and sufficient spectral criterion for the whole family. It does not answer the Chebyshev-set problem or assert everywhere Fréchet differentiability.

## Verification

The independently replayed [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3c4d6a3ef58de6eebeacb4a8288779f8e20d8d04/results/analysis/jourani-thibault-zagrodny-clarke-distance-nonconvexity/lean) verifies the general spectral criterion with the literal Clarke subdifferential in a complete real Hilbert space, the diagonal counterexample on $\ell^2$, its analytic split regular level, and the metric projection assertions. It uses two established generic results as explicit typed inputs: weak sequential compactness of bounded sequences in Hilbert space [2, Theorem 3.18] and the Clarke derivative support formula [3, Proposition 2.1.2(b)], [6, Proposition 2.2(b)]. Only the first is needed for the counterexample. Both are classical theorems under the stated hypotheses, not additional restrictions on the original question. The text gives the explicit analytic chart corresponding to the checked regular level; a manifold chart API is not separately formalized.

## AI Usage

OpenAI Dot developed the ellipsoid construction, weak recovery sequence and conjugate argument, and checked the primary question and related literature. The formalization prompted the moving-base argument in the converse and the general, unscaled operator formulation.

## AI Reviewers

Separate OpenAI Dot researchers checked the original question, the spectral criterion, strict directional conclusion and nonproximal locus. An independent formalization reviewer replayed all nine Lean modules, checked the exact mathematical statements and verified the two cited external inputs.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/jourani-thibault-zagrodny-clarke-distance-nonconvexity/note.pdf) normalized $M$ and used ordinary one-sided quotients in the converse. This revision follows the checked general-$M$ proof, explicitly proves the moving-base inequalities, records the nonempty ellipsoid convention and provides the regular-level chart. The conclusions and scope are unchanged.

## References

[1] Edgar Asplund. Čebyšev sets in Hilbert space. *Transactions of the American Mathematical Society*, 144:235–240, 1969.  
[doi:10.1090/S0002-9947-1969-0253023-7](https://doi.org/10.1090/S0002-9947-1969-0253023-7)

[2] Haim Brezis. *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Springer, 2011.  
[doi:10.1007/978-0-387-70914-7](https://doi.org/10.1007/978-0-387-70914-7)

[3] Frank H. Clarke. *Optimization and Nonsmooth Analysis*. Society for Industrial and Applied Mathematics, 1990.  
[doi:10.1137/1.9781611971309](https://doi.org/10.1137/1.9781611971309)

[4] Simon Fitzpatrick. Metric projections and the differentiability of distance functions. *Bulletin of the Australian Mathematical Society*, 22(2):291–312, 1980.  
[doi:10.1017/S0004972700006596](https://doi.org/10.1017/S0004972700006596)

[5] Abderrahim Jourani, Lionel Thibault, and Dariusz Zagrodny. Differential properties of the Moreau envelope. *Journal of Functional Analysis*, 266(3):1185–1237, 2014.  
[doi:10.1016/j.jfa.2013.11.008](https://doi.org/10.1016/j.jfa.2013.11.008)

[6] Konstantin Sonntag, Bennet Gebken, Georg Müller, Sebastian Peitz, and Stefan Volkwein. A Descent Method for Nonsmooth Multiobjective Optimization in Hilbert Spaces. *Journal of Optimization Theory and Applications*, 203(1):455–487, 2024.  
[doi:10.1007/s10957-024-02520-4](https://doi.org/10.1007/s10957-024-02520-4)

[7] Thomas Strömberg. Propagation of singularities of Moreau envelopes and distance functions in a Hilbert space. *Mathematische Annalen*, 388(2):1119–1161, 2024.  
[doi:10.1007/s00208-022-02546-x](https://doi.org/10.1007/s00208-022-02546-x)
