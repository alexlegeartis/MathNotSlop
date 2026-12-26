# Möbius invariance of critical weighted Riesz energies and residues (2020)

## Question

For a smooth compact oriented embedded $m$-manifold $M$ without boundary in Euclidean space let $\tau_x$ be its oriented unit tangent $m$-vector. Define $$B_\nu(z)=\int_{M\times M}|x-y|^z\langle\tau_x,\tau_y\rangle\,dA_x\,dA_y$$ initially for $\operatorname{Re}z>-m$ and then by meromorphic continuation. O’Hara (O’Hara 2023), Section 6(1), p. 43 (2020 version), asks:

> Is $\nu$-weighted energy or residue, depending on the parity of $m$, at $z=-2m$ Möbius invariant when $m\ge3$ (cf. Proposition 3.8)?

Proposition 3.8 gives the result for $m=1,2$ and boundaries of compact bodies. The 2022 revision still records the general residue problem as open just after that proposition.

<div class="theorem">

**Theorem 1**. *For every $m\ge1$ and arbitrary codimension, $B_\nu(-2m)$ when $m$ is odd and $\operatorname{Res}_{z=-2m}B_\nu(z)$ when $m$ is even are invariant under every Möbius transformation for which the image of $M$ is compact, using its transported orientation.*

</div>

## The mixed Hessian and a Stokes identity

All forms are restricted to $M\times M\setminus\Delta$, with product orientation. Set $r=|x-y|$ and $$A=\sum_i dx_i\wedge dy_i,\quad a=r^{-2}A,\quad
b=d_x\log r,\quad c=d_y\log r,\quad D=b\wedge c,\quad \Omega=d_xc.$$ Direct differentiation gives $\Omega=-a-2D$, $d_yb=-\Omega$, $d_x\Omega=d_y\Omega=0$, and $D^2=0$. Indeed, for $w=x-y$, $b=w\cdot dx/r^2$, $c=-w\cdot dy/r^2$ and $$\Omega=-r^{-2}\sum_{ij}(\delta_{ij}-2w_iw_j/r^2)dx_i\wedge dy_j.$$ The conformal mixed Hessian is the classical Möbius invariant two-form (O’Hara 2008). For a Möbius map $F$ with no pole on $M$ the distance identity is $$\log|F(x)-F(y)|=\log r+g(x)+g(y)$$ for a smooth $g$ on $M$ (unit inversion gives $g(x)=-\log|x|$). The separate terms vanish under $d_xd_y$; hence $\Omega$ is invariant.

For smooth $h$ define $$J(s;h)=\int r^s h\,\Omega^m,\qquad P(s;h)=\int r^s h\,a^m$$ for $\operatorname{Re}s>m$. Expansion in oriented tangent bases shows that $$P(s;h)=c_m\int r^{s-2m}h\langle\tau_x,\tau_y\rangle\,dA_xdA_y,
\quad c_m=m!(-1)^{m(m-1)/2}.$$ In particular $P(s;1)=c_m B_\nu(s-2m)$. For $f$ depending only on $x$, apply Stokes to $r^sf(x)b\wedge\Omega^{m-1}$. Its bidegree is $(m,m-1)$ so its $x$ derivative vanishes; its $y$ derivative is $$-r^sf(x)(\Omega^m+sD\wedge\Omega^{m-1}).$$ For $f$ depending only on $y$ use $r^sf(y)c\wedge\Omega^{m-1}$, which gives the opposite sign. The excised tube boundary at parameter distance $\epsilon$ from the diagonal contributes $O(\epsilon^{\operatorname{Re}s-m})$: the primitive has norm $O(\epsilon^{\operatorname{Re}s-(2m-1)})$ and the boundary measure is $O(\epsilon^{m-1})$. This tends to zero. Stokes therefore gives, for either separate weight, $$J(s;f)+s\int r^sfD\wedge\Omega^{m-1}=0.$$ Using $a=-\Omega-2D$ and $D^2=0$, we obtain $$J(s;f)=(-1)^m\frac{s}{s-2m}P(s;f).
\tag{1}$$ The identity extends by meromorphic continuation.

## Parity and the critical invariant

For either $P$ or $J$ with arbitrary smooth weight $h$, near the diagonal use $y=\exp_x(\rho u)$ with $u$ a unit tangent vector and $\rho$ a signed radial parameter. The quotient $(y-x)/\rho$ is smooth with nonzero norm near zero, so $r=|\rho|R(x,u,\rho)$ with $R$ smooth positive. The reflected pairing in $\Omega^m$ and ordinary pairing in $a^m$, after removing their common $r^{-2m}$ factor, are smooth in these variables including $\rho=0$. The polar volume is $\rho^{m-1}$ times a smooth factor for $\rho>0$. Integrating over $u$ first reduces the singular integral to $$\int_0^\epsilon \rho^{s-m-1}\phi(x,\rho,s)\,d\rho$$ with $\phi$ smooth and even in signed $\rho$ by $(u,\rho)\mapsto(-u,-\rho)$. It is holomorphic in $s$, also for a smooth weight $h_s$ holomorphic near zero. Subtracting a sufficiently long Taylor polynomial shows simple possible poles only at $s=m-2j$. In particular, no pole at zero when $m$ is odd, and at most a simple pole when $m$ is even. Compactness gives uniform bounds and holomorphic remainders. Thus (1) implies $J(s;f)=O(s)$ for odd $m$ and $O(1)$ for even $m$ for all separate weights.

Pull back $J$ from $F(M)$ by invariance of $\Omega$. Since $$e^{s(g(x)+g(y))}=1+s(g(x)+g(y))+s^2 H_s(x,y)$$ where $H_s$ is smooth and holomorphic, the difference of the two $J(s;1)$ integrals is $$sJ(s;g(x))+sJ(s;g(y))+s^2J(s;H_s).$$ For odd $m$ this is $O(s^2)$ by (1) and parity. For even $m$ it is $O(s)$ by the simple-pole bound. Multiplying by $(-1)^m(s-2m)/s$ via (1), the difference of $P$ is respectively $O(s)$ or $O(1)$. Hence odd values and even residues at $s=0$ coincide. Divide by $c_m$ to prove the theorem.

## Related work and scope

The invariant two-form and regularization methods are classical (O’Hara 2008; O’Hara and Solanes 2015); O’Hara (O’Hara 2023) proves the restricted cases mentioned above and the separate unweighted invariant. The new argument is the exact relation (1) with a separate weight, removing the potentially non-invariant terms in both parities. Targeted searches found no later general solution. No invariance of the even-dimensional finite part is asserted.

## AI Usage

OpenAI Dot developed the Stokes and parity argument and researched the primary and adjacent literature.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, differential forms, boundary exponent, meromorphic continuation and transformation identity. No human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-langevin" class="csl-entry">

O’Hara, Jun. 2008. “Energy of Knots and the Infinitesimal Cross Ratio.” *Geometry & Topology Monographs*. <https://doi.org/10.2140/gtm.2008.13.421>.

</div>

<div id="ref-ohara" class="csl-entry">

———. 2023. “Residues of Manifolds.” *Journal of Geometric Analysis* 33: 357. <https://doi.org/10.1007/s12220-023-01393-9>.

</div>

<div id="ref-solanes" class="csl-entry">

O’Hara, Jun, and Gil Solanes. 2015. “Möbius Invariant Energies and Average Linking with Circles.” *Tohoku Mathematical Journal* 67: 51–82.

</div>

</div>
