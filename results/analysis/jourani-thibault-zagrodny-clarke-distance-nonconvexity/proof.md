# Singleton Clarke distance subdifferentials without convexity (2013)

We answer negatively a question of Jourani, Thibault and Zagrodny. An ellipsoid boundary defined by a uniformly positive bounded self-adjoint operator has an everywhere singleton Clarke subdifferential of squared distance exactly when the top spectral value is not an eigenvalue. This furnishes bounded, norm-closed, real-analytic nonconvex examples in Hilbert space.

<div class="theorem">

Let $A$ be a bounded self-adjoint operator on a real Hilbert space $H$, with $0<cI\le A\le MI$ and $M=\|A\|$. For the ellipsoid boundary $S=\{x:\langle Ax,x\rangle=1\}$, the Clarke subdifferential of $d_S^2$ is a singleton everywhere if and only if $M$ is not an eigenvalue.

</div>

<div class="proof">

*Proof.* Scaling $A$ and dilating the coordinates reduce to $M=1$. Write $q(x)=\|x\|^2$, $Q(x)=\langle Ax,x\rangle$, $K=\{Q\le1\}$, and $B=I-A$. With $I_T$ the indicator taking value zero on $T$ and $+\infty$ elsewhere, define $$f=q+I_S,\qquad F=1+q-Q+I_K.$$ We have $F\le f$ with equality on $S$; $F$ is convex and weakly lower semicontinuous. Suppose $1$ is not an eigenvalue. Then $\langle Bx,x\rangle>0$ for $x\ne0$, making $F$ strictly convex on the weakly compact convex set $K$.

Choose unit vectors $u_n$ with $Q(u_n)\to1$. Weak lower semicontinuity of the positive quadratic form of $B$, together with its injectivity, forces every weak cluster point to be zero. Thus $u_n\rightharpoonup0$ by weak sequential compactness of the Hilbert ball. For $x$ in the interior of $K$ choose $t_n>0$ so $Q(x+t_nu_n)=1$. The positive quadratic root satisfies $t_n\to\sqrt{1-Q(x)}$, since $\langle Ax,u_n\rangle\to0$ and $Q(u_n)\to1$. Hence $s_n=x+t_nu_n\in S$ tends weakly to $x$, and $$q(s_n)\longrightarrow q(x)+1-Q(x)=F(x).$$ For $x\in S$ equality $F(x)=f(x)$ suffices. For every $p\in H$, the displayed recovery sequence gives $\langle p,x\rangle-F(x)\le f^*(p)$ for every $x\in K$. It follows that $F^*=f^*$, since the opposite inequality follows from $F\le f$. The classical distance conjugate identity  gives $$d_S^2(x)=q(x)-f^*(2x)=q(x)-F^*(2x).$$

For each $p$, weak compactness and strict convexity give a unique maximizer $z_p\in K$ of $\langle p,z\rangle-F(z)$. The convex conjugate $F^*$ is finite and Lipschitz since $K$ is bounded; its convex subdifferential is $\{z_p\}$ by Fenchel duality. To see the required strict directional conclusion directly, if $p_n\to p$, weak compactness, upper semicontinuity of the maximized objective and continuity of $F^*$ imply every weak cluster point of $z_{p_n}$ is $z_p$. Thus $z_{p_n}\rightharpoonup z_p$. For any fixed $v$ and $h_n\downarrow0$, the difference quotient of $F^*$ between $p_n$ and $p_n+h_nv$ lies between $\langle v,z_{p_n}\rangle$ and $\langle v,z_{p_n+h_nv}\rangle$. Both converge to $\langle v,z_p\rangle$. This proves strict Gâteaux differentiability, including the moving-base quotients defining the Clarke generalized derivative. Therefore $$\partial_C d_S^2(x)=\{2x-2z_{2x}\}.$$

Conversely, if $Au=u$ for a unit vector $u$, the points $\pm u$ both belong to $S$, and $d_S^2(0)=1$. For $t>0$, $d_S^2(\pm tu)\le(1-t)^2$. A singleton Clarke subdifferential would imply a linear directional derivative at zero, whereas ordinary one-sided directional quotients along both $u$ and $-u$ have upper limit at most $-2$. This is impossible. ◻

</div>

# Counterexample and metric projection

On $\ell^2$ take the diagonal operator $Ae_n=(1-1/(n+1))e_n$. The ellipsoid boundary is nonempty, bounded, norm-closed and centrally symmetric, but excludes zero, hence is nonconvex. It is an analytic hypersurface since the derivative $2Ax$ of $Q$ never vanishes on $S$. Its top spectral value 1 is not an eigenvalue. Scaled basis vectors in $S$ converge weakly to zero, so it is not weakly closed. The distance at zero is 1, but there is no nearest point.

More generally in the normalized case the set of points having no nearest point is precisely $B(\operatorname{int}K)$. Indeed the unique maximizer $z_{2x}$ is interior exactly when $x=Bz_{2x}$, by the first-order condition and strict convexity. A nearest point exists exactly when $z_{2x}\in S$, since equality $F=f$ holds on $S$. At every point where a nearest point exists it is unique.

# Related work and scope

The conjugate identity is classical . Fitzpatrick  and Strömberg  exhibit missing projections with differentiability at individual points, and the original article  proves positive converses for weakly closed or proximal sets. Our example is norm-closed but neither weakly closed nor proximal everywhere. It does not answer the Chebyshev-set problem or assert everywhere Fréchet differentiability. The new claim is the global singleton property and its exact spectral criterion; the current literature and catalogue check found no matching global counterexample.

## AI Usage

OpenAI Dot developed the ellipsoid boundary construction, weak recovery sequence and conjugate argument, and checked the exact original question and related literature.

## AI Reviewers

Independent OpenAI Dot review verified the spectral criterion, strict directional derivative, nonproximal locus and hypotheses of the prior positive results.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
