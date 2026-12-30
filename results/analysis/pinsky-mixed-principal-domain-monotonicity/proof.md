# Failure of domain monotonicity for a mixed principal eigenvalue (2005)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The principal eigenvalue of the Laplacian with Dirichlet data on a fixed interior obstacle and Neumann data on the exterior boundary can increase when the exterior domain is enlarged, even if the smaller domain is smooth and convex. We construct a planar example with a disk obstacle. An almost tangent obstacle forces a large tangential logarithmic derivative of the positive ground state along part of the Neumann boundary, where an outward deformation has positive first variation. This answers a question of Pinsky (2005).

## Original question

Let $\lambda_0(\Omega,A)$ be the principal eigenvalue of $-\tfrac12\Delta$ in $\Omega\setminus\overline A$, with $u=0$ on $\partial A$ and $\partial_nu=0$ on $\partial\Omega$. Here $\Omega$ is a bounded smooth domain and $A\Subset\Omega$ is a smooth subdomain. Pinsky [1] proved that domain monotonicity can fail without convexity of the smaller domain, using a thin-neck example. He also established sufficient conditions for monotonicity: for example, when $A$ is a disk and there is an intermediate disk concentric with $A$ separating the two outer boundaries (Theorem 1). He asked the following question in the author manuscript, p. 4.

> For $A\Subset\Omega_1\subset\Omega_2$ with $\Omega_1$ convex, can $\lambda_0(\Omega_2,A)>\lambda_0(\Omega_1,A)$ hold?
>
> — [Pinsky, 2005, Open Problem, author manuscript p. 4](https://math-faculty.net.technion.ac.il/files/2021/05/On-domain-monotonicity-for-the-principal-eigenvalue-of-the-Laplacian.pdf#page=4)

We prove that it can.

**Theorem.**

There exist a bounded convex $C^\infty$ domain $\Omega_1\subset\mathbb R^2$, a disk $A\Subset\Omega_1$, and a bounded $C^\infty$ domain $\Omega_2$ such that $\overline\Omega_1\subset\Omega_2$ and
$$
\lambda_0(\Omega_2,A)>\lambda_0(\Omega_1,A).
$$


We use the unscaled eigenvalue $\mu(\Omega,A)=2\lambda_0(\Omega,A)$ in the proof. Its Rayleigh quotient is
$$
\mu(\Omega,A)=\inf_{\substack{v\in H^1(D)\setminus\{0\}\\v|_{\partial A}=0}}
\frac{\int_D|\nabla v|^2}{\int_D v^2},
\qquad D=\Omega\setminus\overline A.
$$
For our smooth connected domains the minimum is positive and simple; a corresponding real eigenfunction is strictly positive in $D$ and can be normalized to have squared $L^2$ norm one. Indeed the variational minimum exists by compact Sobolev embedding. The absolute value of any real minimizer is also a minimizer, so the strong maximum principle gives strict positivity for that absolute value. This precludes sign-changing ground states, hence implies simplicity. Elliptic regularity gives smoothness up to both disjoint boundary components.

## A convex domain with an almost tangent obstacle

Let $\chi$ be the smooth convex function equal to zero for $s\le0$, with $\chi''(s)=e^{-1/s}$ for $s>0$. Set
$$
F(x,y)=\chi(|x|-3)+\chi(1-y)+\chi(y-4),
\qquad \Omega=\{F<\chi(1)\}.
$$
The first summand is smooth even at $x=0$ because it is constant nearby. All summands are convex, and $F\to\infty$ at infinity. On $\{F=\chi(1)\}$ at least one summand has positive argument, and its derivative cannot be canceled by another active derivative in the same coordinate. Thus $\Omega$ is bounded, convex and smooth. It contains $(-3,3)\times(0,4)$, and its boundary contains $(-3,3)\times\{0\}$.

For $0<\delta<1/2$, let $c=(0,1)$, $a_\delta=1-\delta$,
$$
A_\delta=B(c,a_\delta),\qquad
D_\delta=\Omega\setminus\overline{A_\delta}.
$$
Each $A_\delta\Subset\Omega$. The limiting closed unit disk touches $\partial\Omega$ only at $(0,0)$. The domains $D_\delta$, including $D_0$, are connected: in polar coordinates about $c$ they have $a_\delta<r<R(\theta)$ for the continuous radial function $R$ of $\Omega$, and $R(\theta)>1$ except at the downward direction. At $\delta=0$ the remaining angles form a connected open interval, and for $\delta>0$ all angles are available.

Let $\mu_\delta=\mu(\Omega,A_\delta)$ and $u_\delta$ be its positive normalized eigenfunction. A fixed smooth test function supported near $(0,3)$ gives $\mu_\delta\le M_0$ for some finite $M_0>0$. Extend $u_\delta$ by zero inside $A_\delta$ to $U_\delta\in H^1(\Omega)$. The zero trace at the inner boundary implies
$$
\|U_\delta\|_2=1,\qquad \|\nabla U_\delta\|_2^2=\mu_\delta\le M_0.
$$

We need a uniform bound on $U_\delta$ independent of the shrinking gap. For nonnegative $\psi\in H^1(\Omega)$, integration by parts gives
$$
\int_\Omega\nabla U_\delta\cdot\nabla\psi
 \le\mu_\delta\int_\Omega U_\delta\psi.
$$
The outer normal derivative on $\partial\Omega$ is zero, and the derivative in the outward normal direction of $D_\delta$ on $\partial A_\delta$ is nonpositive, since $u_\delta$ is nonnegative and vanishes there. For each fixed $\delta$, smoothness up to the separated boundaries permits the test $\psi=U_\delta^{p-1}$, $p\ge2$. It yields
$$
\int_\Omega|\nabla U_\delta^{p/2}|^2
 \le\frac{p^2M_0}{4(p-1)}\int_\Omega U_\delta^p.
$$
By the fixed-domain Sobolev embedding $H^1(\Omega)\hookrightarrow L^4(\Omega)$,
$$
\|U_\delta\|_{2p}
 \le\left[C\left(1+\frac{M_0p^2}{4(p-1)}\right)\right]^{1/p}
 \|U_\delta\|_p.
$$
Iteration for $p=2,4,8,\ldots$ gives a uniform finite bound $M_1$ on $\|U_\delta\|_\infty$. The product of constants converges because the sum of $\log p/p$ over these values of $p$ converges. Continuity gives the same bound on $\overline D_\delta$.

## The ground state near the Neumann boundary

We first show that $u_\delta(0,0)\to0$. Reflect $u_\delta$ evenly across the flat Neumann segment $y=0$. In the local rectangle $|x|<3$, $|y|<3$, the reflected function solves $-\Delta u=\mu_\delta u$ away from the two disks centered at $c=(0,1)$ and $c'=(0,-1)$ with radius $a_\delta$. This follows by weak reflection across the line and interior elliptic regularity.

Take $b=3/2$ and, for $a_\delta\le s\le b$, define
$$
\begin{split}
w_\delta(s)&=K_\delta\log(s/a_\delta)
-\frac{M_0M_1}{4}(s^2-a_\delta^2),\\
K_\delta&=\frac{M_1+(M_0M_1/4)(b^2-a_\delta^2)}
                  {\log(b/a_\delta)}.
\end{split}
$$
This radial function about $c$ satisfies $-\Delta w_\delta=M_0M_1$ in the annulus, with $w_\delta(a_\delta)=0$ and $w_\delta(b)=M_1$. It is nonnegative because it is concave as a function of $\log s$. The annulus lies in the reflected rectangle. Remove any part of the second closed disk meeting the annulus. On the boundary of the resulting region, $w_\delta\ge u_\delta$: on the inner and reflected disk boundaries the ground state is zero, and on the outer annular circle it is at most $M_1$. Moreover
$$
-\Delta(w_\delta-u_\delta)=M_0M_1-\mu_\delta u_\delta\ge0.
$$
The minimum principle proves $w_\delta\ge u_\delta$ in this region. In particular,
$$
0<u_\delta(0,0)\le w_\delta(1)
 \le K_\delta\log(1/a_\delta)\longrightarrow0,
$$
since $K_\delta$ stays bounded as $a_\delta\uparrow1$.

On the other hand, $u_\delta(2,0)$ stays positive along a sequence $\delta_j\downarrow0$. By the uniform $H^1(\Omega)$ bound and Rellich compactness, take a subsequence with $U_{\delta_j}\rightharpoonup U_0$ in $H^1$, $U_{\delta_j}\to U_0$ in $L^2$, and $\mu_{\delta_j}\to\mu_*\in[0,M_0]$. The limit is nonnegative, of squared $L^2$ norm one, and vanishes in $B(c,1)$. It therefore is nonzero on the connected domain $D_0$. Passing the equation to the limit on compact subsets and using the strong maximum principle gives $U_0>0$ in $D_0$.

In a fixed small half-disk about $(2,0)$ away from both the limiting hole and the ends of the flat segment, reflect evenly as before. The reflected functions solve the constant-coefficient equations with bounded eigenvalues and converge in $L^2$. Interior estimates, followed by Sobolev embedding, give convergence in $C^1$ on a smaller full disk. The limiting reflected solution is nonnegative and nonzero, so it is positive at $(2,0)$ by the strong maximum principle. Thus $u_{\delta_j}(2,0)\to U_0(2,0)>0$.

For every fixed $\delta>0$, $u_\delta(x,0)$ is smooth and strictly positive on $0\le x\le2$, by local reflection. Consequently
$$
\int_0^2\partial_x\log u_{\delta_j}(x,0)\,dx
=\log u_{\delta_j}(2,0)-\log u_{\delta_j}(0,0)
\longrightarrow+\infty.
$$
For a sufficiently large $j$ there is $x_j\in(0,2)$ where
$\partial_x\log u_{\delta_j}(x_j,0)>\sqrt{M_0}$.
Fix this $\delta=\delta_j$ and abbreviate $A=A_\delta$, $D=D_\delta$, $\mu=\mu_\delta$ and $u=u_\delta$. At $(x_j,0)$ we have
$$
|\nabla_\tau u|^2-\mu u^2>0,
$$
where $\nabla_\tau$ denotes the tangential gradient. By continuity this inequality holds on an open boundary arc.

## An outward deformation

The classical Hadamard formula for a moving Neumann boundary has the density $|\nabla_\tau u|^2-\mu u^2$; see Grinfeld ([5], Eq. (8)). We give a variational derivation for the present mixed problem, where the inner Dirichlet boundary is fixed (compare also Eq.~(11) of that reference).

Let $V$ be a smooth vector field supported in an outer boundary collar disjoint from $A$. For small $t$, let $\Phi_t(z)=z+tV(z)$, a diffeomorphism, and $\Omega_t=\Phi_t(\Omega)$. Pull the Rayleigh quotient for $\mu(t)=\mu(\Omega_t,A)$ back to the fixed zero-trace space on $D$. Its numerator and denominator are
$$
a_t(v)=\int_D J_t|D\Phi_t^{-T}\nabla v|^2,\qquad
b_t(v)=\int_D J_tv^2,\qquad J_t=\det D\Phi_t.
$$
Both forms have first-order expansions uniform on bounded $H^1$ sets. Write $R_t=a_t/b_t$ and normalize a positive pulled-back minimizer $v_t$ by $b_t(v_t)=1$. The forms are uniformly equivalent to their values at $t=0$. Testing with $u$, then taking weak $H^1$ and strong $L^2$ limits of the bounded $v_t$, shows $\mu(t)\to\mu$ and $v_t\to u$ in $L^2$ by simplicity. Convergence of the energies gives $v_t\to u$ strongly in $H^1$. For $t>0$ the Rayleigh principle yields
$$
R_t(v_t)-R_0(v_t)\le\mu(t)-\mu
 \le R_t(u)-R_0(u).
$$
Dividing by $t$ and taking the limit gives
$$
\mu'(0+)=a'_0(u)-\mu b'_0(u)
=\int_D\left[(\operatorname{div}V)(|\nabla u|^2-\mu u^2)
 -2\nabla u^\top DV\nabla u\right].
$$
Using $-\Delta u=\mu u$, the integrand is the divergence of
$$
V(|\nabla u|^2-\mu u^2)-2(V\cdot\nabla u)\nabla u.
$$
Since $V=0$ near $\partial A$ and $\partial_nu=0$ on $\partial\Omega$, the divergence theorem gives
$$
\mu'(0+)=\int_{\partial\Omega}
 (|\nabla_\tau u|^2-\mu u^2)(V\cdot n)\,ds.
$$

Set $B=|\nabla_\tau u|^2-\mu u^2$ on $\partial\Omega$. Choose a nonnegative smooth bump $h$, not identically zero, supported on the arc where $B>0$. Then $\int Bh>0$. For sufficiently small $\eta>0$ we also have $\int B(h+\eta)>0$. Take $V=(h+\eta)n$ on $\partial\Omega$, extended smoothly with an outer collar cutoff to vanish near $A$. This ensures $\mu'(0+)>0$. Since the normal speed $h+\eta$ is strictly positive everywhere, for small $t>0$ the new boundary is a strictly outward normal graph over $\partial\Omega$, hence $\overline\Omega\subset\Omega_t$. The fixed disk $A$ remains compactly embedded, and $\Omega_t$ is smooth and bounded.

Thus $\mu(\Omega_t,A)>\mu(\Omega,A)$ for sufficiently small $t>0$. Taking $\Omega_1=\Omega$ and $\Omega_2=\Omega_t$ proves the theorem. The rescaling $\mu=2\lambda_0$ preserves the strict inequality. No assumption on the convexity of $\Omega_2$ is needed. $\square$

## Related work

The example here differs from Pinsky’s nonconvex thin-neck example and does not satisfy his intermediate concentric-disk sufficient condition. This concerns the fixed-obstacle principal eigenvalue. Related but distinct are the counterexamples to monotonicity of the Neumann heat kernel [2], domain monotonicity for the whole-boundary Robin problem [3], and monotonicity of the second exterior Robin eigenvalue [4].

## AI Usage

OpenAI Dot led the research, construction, and preparation of the proof.

## AI Reviewers

A separate OpenAI Dot reviewer checked the proof, original question, and scope of prior results.

## References

1. R. G. Pinsky, *On domain monotonicity for the principal eigenvalue of the Laplacian with a mixed Dirichlet–Neumann boundary condition*. In Geometry, Spectral Theory, Groups, and Dynamics, Contemporary Mathematics 387, American Mathematical Society, 2005, 245–252. [doi:10.1090/conm/387/07245](https://doi.org/10.1090/conm/387/07245); [author manuscript](https://math-faculty.net.technion.ac.il/files/2021/05/On-domain-monotonicity-for-the-principal-eigenvalue-of-the-Laplacian.pdf).

2. R. F. Bass and K. Burdzy, [*On domain monotonicity of the Neumann heat kernel*](https://digital.lib.washington.edu/bitstreams/0ac7dfb6-fc3d-458c-8a73-881e04bb464e/download). Journal of Functional Analysis 116 (1993), 215–224.

3. T. Giorgi and R. G. Smits, *Monotonicity results for the principal eigenvalue of the generalized Robin problem*. Illinois Journal of Mathematics 49 (2005), 1133–1143. [doi:10.1215/ijm/1258138130](https://doi.org/10.1215/ijm/1258138130).

4. D. Krejčiřík and V. Lotoreichik, *Optimisation and monotonicity of the second Robin eigenvalue on a planar exterior domain*. Calculus of Variations and Partial Differential Equations 63 (2024), article 223. [doi:10.1007/s00526-024-02824-3](https://doi.org/10.1007/s00526-024-02824-3); [arXiv:2307.14286](https://arxiv.org/abs/2307.14286).

5. P. Grinfeld, *Hadamard's formula inside and out*. Journal of Optimization Theory and Applications 146 (2010), 654–690. [doi:10.1007/s10957-010-9681-6](https://doi.org/10.1007/s10957-010-9681-6).
