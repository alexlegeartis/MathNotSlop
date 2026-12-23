# Original question

Let $X$ be the rotationally invariant, *uncensored* symmetric $\alpha$-stable process on $\mathbb R^n$, with $n\ge2$ and $0<\alpha<2$. For a graph domain $$D=\{(x',x_n):x_n>\Gamma(x')\},\qquad \rho(x)=\operatorname{dist}(x,D^c),$$ write $D_1=\{\rho\ge1\}$ and $u(x)=\mathbb P_x(X_{\tau_{D\setminus D_1}}\in D_1)$. Here the exit is immediate when starting outside the strip. For the exponents $\alpha(1-1/\beta)$ and $\alpha/\beta$ in (7.6) and (7.8), respectively, the authors write:

> “\[I\]t is an open problem if they can actually be replaced by $\alpha/2$. We conjecture it is true for $\beta>\alpha$.” *Bogdan, Burdzy and Chen (2003), Appendix, p. 150 (Bogdan, Burdzy, and Chen 2003).*

The process underlying these two displays is uncensored despite the paper’s title.



**Theorem 1**. *If $1<\beta\le2$ and $H=[\nabla\Gamma]_{\beta-1}<\infty$, then $$c\big(\rho(x)^{\alpha/2}\wedge1\big)
 \le u(x)\le C\big(\rho(x)^{\alpha/2}\wedge1\big),$$ where the constants depend only on $n,\alpha,\beta,H$. For every $0<\eta<\min\{\beta-1,\alpha/2\}$, the normalized function $u/\rho^{\alpha/2}$ has a positive locally $\eta$-Hölder boundary trace. The local bounds are uniform on patches of a fixed radius.*



# Uniform charts and a fixed inner cap

Let $Q$ be a closest boundary point to an interior point $x$ near the boundary. The vector $x-Q$ is $\rho(x)b$, where $b$ is the inward unit normal. We first record why charts obtained by rotation have uniform quantitative regularity even if the gradients of $\Gamma$ are not uniformly bounded.

In the original horizontal coordinates centered at $Q$, write the boundary parametrization as $T w+e_n E(w)$, where $Tw=(w,a\cdot w)$, $a=\nabla\Gamma(Q')$, and $E(0)=\nabla E(0)=0$, $[\nabla E]_{\beta-1}\le H$. If $\pi$ is the orthogonal projection onto the tangent plane, the projected chart in the $T$-coordinates is $$w+T^{-1}\pi e_n\,E(w).$$ Since $\|T^{-1}\|\le1$, this is the identity plus a $1/4$-Lipschitz perturbation on a ball of fixed sufficiently small radius. Contraction gives the inverse on a tangent ball of half that radius, and the derivative of the inverse has uniformly bounded Hölder norm by the inverse derivative formula. The height in the normal direction is $b_n E(w)$, so its transformed graph $g$ has uniformly bounded $C^{1,\beta-1}$ norm, $g(0)=\nabla g(0)=0$, and $|g(z')|\le C_0 |z'|^\beta$. All boundary points in a smaller ball are captured because their original horizontal distance is at most their Euclidean distance.

Rotate and translate so that $Q=0$, $b=e_n$. For a small fixed $a_0$, the open $a_0$-neighborhood $V_0$ of the closed horizontal disk of radius $a_0$ at height $a_0$ is $C^{1,1}$ and agrees with the upper half-space in $B(0,a_0/2)$. Indeed the squared distance to this convex set has Lipschitz gradient, which is nonzero at the boundary level. Apply the vertical shear $$(z',z_n)\longmapsto(z',z_n+C_0|z'|^\beta).$$ Its image $V$ is a bounded $C^{1,\beta-1}$ domain above $g$. Choose $a_0$ sufficiently small that it lies in the chart and in $B(0,1/2)$, hence in $D\setminus D_1$. This is one fixed model up to isometry. The shear is locally bi-Lipschitz and fixes the normal line, so for $x=\rho e_n$ with small $\rho>0$, $x\in V$ and $\operatorname{dist}(x,V^c)\ge c\rho$.

# The upper bound and the trace

Set $s=\alpha/2$ and $L=-(-\Delta)^s$, with the stable normalization. Extend $u$ by zero outside $D$ and by one on $D_1$. It is bounded and regular harmonic for $X$ in the strip by the strong Markov property. In particular $Lu=0$ there, as follows also from the stable ball Poisson formula. In a sufficiently small fixed ball about $Q$, the strip coincides with $D$. The local Dirichlet theorem of Ros-Oton and Serra (Ros-Oton and Serra 2017, Theorem 1.2) applies to the bounded function $u$ with zero data on the local complement, and gives $u/\rho^s\in C^\eta$ up to the boundary for $0<\eta<\min\{\beta-1,s\}$. The chart bounds give uniform constants. If using a bounded comparison domain, shear a fixed flat cap by the chart height times a cutoff so that it agrees with $D$ on a smaller ball. Its distance function then agrees with $\rho$ on a still smaller ball. This proves the near-boundary upper bound, and $u\le1$ gives the rest.

# The lower bound

For the fixed cap $V$, the torsion $w(y)=\mathbb E_y\tau_V$ satisfies $Lw=-1$ inside and vanishes outside. By (Ros-Oton and Serra 2017, Lemma 2.10), for a compact interior ball $K$ there is a subsolution $\phi$ with $L\phi\ge1$ on $V\setminus K$, vanishing outside $V$, and comparable to $\operatorname{dist}(\cdot,V^c)^s$ inside. The torsion has a positive lower bound on $K$ by interior-ball comparison. A small constant times $\phi$ therefore lies below $w$ on $K$ and outside $V$, and the maximum principle gives that inequality throughout $V$. For small $\rho(x)$, this gives $\mathbb E_x\tau_V\ge c\rho(x)^s$.

By the original deep-layer volume estimate (Bogdan, Burdzy, and Chen 2003, Lemma 7.5), a fixed $S$ gives $|E_Q|\ge1$, where $E_Q=D_1\cap B(Q,S)$. This target is separated from $V$. The Lévy system gives $$\mathbb P_x(X_{\tau_V}\in E_Q)=
 \mathbb E_x \int_0^{\tau_V}\int_{E_Q}
       \frac{c_{n,\alpha}}{|X_t-z|^{n+\alpha}}\,dz\,dt
 \ge c'\mathbb E_x\tau_V .$$ An exit from $V$ that lands in $E_Q$ is a success for $u$, proving $u(x)\ge c''\rho(x)^s$ for small $\rho(x)$. In the remaining range $\rho_0\le\rho(x)<1$, choose $r<\rho_0/2$ with $|B(0,2r)|<1/2$. The ball $B(x,r)$ lies in $D$. Its exit into $E_Q\setminus B(x,2r)$ guarantees success, and the same jump comparison gives a positive uniform lower bound, since this target has volume at least $1/2$ and is at uniformly bounded distance. In $D_1$ the value is one. This completes the proof, and the lower bound makes the trace strictly positive.

# Related Work

Bogdan, Burdzy and Chen already proved the powers in (7.6) and (7.8), and their argument gave the sharp conclusion for $\beta=2$. Their deep-layer volume estimate and Lévy-system comparison are used above. The later $C^{1,\eta}$ boundary theorem and subsolution of Ros-Oton and Serra replace the shrinking tangent balls by one fixed cap. The conclusion concerns the uncensored exit probability only; it is not a new general boundary regularity theorem or a statement about the censored exponent.

# AI Usage

OpenAI Dot developed the uniform tangent rechart and fixed cap, and connected the established fractional torsion barriers to the original deep-layer jump comparison.

# AI Reviewers

An independent OpenAI Dot pass checked the exact appendix scope, the uniform chart and cap, the two cited boundary results and the Lévy-system comparison.





Bogdan, Krzysztof, Krzysztof Burdzy, and Zhen-Qing Chen. 2003. “Censored Stable Processes.” *Probability Theory and Related Fields* 127: 89–152. <https://doi.org/10.1007/s00440-003-0275-1>.





Ros-Oton, Xavier, and Joaquim Serra. 2017. “Boundary Regularity Estimates for Nonlocal Elliptic Equations in $C^1$ and $C^{1,\alpha}$ Domains.” *Annali Di Matematica Pura Ed Applicata* 196 (5): 1637–68. <https://doi.org/10.1007/s10231-016-0632-1>.




