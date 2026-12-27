# Sharp systole decay with infinite fundamental group, and nonmonotonicity under Calabi flow

The ordinary systole \(s\) is the length of a shortest noncontractible loop. The stable \(1\)-systole is the least stable norm of a nontorsion integral \(1\)-class when such classes exist. The latter is nondecreasing under smooth Ricci flow. On his undated prize page Mikhail Katz asks for

> “a nontrivial systolic phenomenon in the context of the Hamilton-Perelman Ricci flow”.
>
> [Katz, Poincaré prize, opening paragraph](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html)

The historical $50 offer (€50 for European contestants) is open-ended. The separate Calabi-flow hope below is a definite assertion. We make no claim about availability, prize eligibility or priority.

## Sharp decay on an infinite cyclic fundamental group

**Theorem 1.** Let \(n\ge3\), \(m=\lfloor(n-1)/2\rfloor\), \(\theta_1,\ldots,\theta_m\in[0,\pi]\), \(\Theta=\max_j\theta_j\), and \(R>0\) with \(R\Theta\le1\). There is a smooth metric \(g_0\) on \(S^{n-1}\times S^1\) such that

\[
s(g_0)=1,\qquad \operatorname{stsys}_1(g_0)=(1+R^2\Theta^2)^{-1/2}.
\]

Every shortest essential loop generates the fundamental group and has normal holonomy angles \(\theta_j\). Under unnormalized Ricci flow \(\partial_tg=-2\operatorname{Ric}\) from \(g_0\),

\[
s(g(t))^2=1-4t\sum_j\theta_j^2+O(t^2)\qquad(t\downarrow0).
\]

All angles equal to \(\pi\) give the sharp orientable slope \(-4m\pi^2\). The gap to the stable systole tends to zero with \(R\). The remainder estimate depends on \(R\).

### One energy inequality for all windings

Write \(p=(z,w)\in\mathbb C^m\oplus\mathbb R^{n-2m}\). Rotate each complex plane by \(\theta_j\) and fix the real block to define \(A\). Let \(B\) have eigenvalue \(\theta_j^2\) on plane \(j\) and zero on the real block. On the round sphere \(S_R^{n-1}\) times the line set

\[
u(p)=\langle Bp,p\rangle,\qquad a=(1+u)^{-1/2},\qquad g_0=g_S+a^2d\tau^2.
\]

Take the quotient by \((p,\tau)\mapsto(Ap,\tau+1)\). This is a free, properly discontinuous isometric action. The map \((p,\tau)\mapsto(A^{-\tau}p,\tau\bmod1)\) identifies the quotient smoothly with the product. Simple connectivity of the sphere identifies homotopy classes with windings \(k\in\mathbb Z\).

For \(C^1\) lifts on \([0,1]\) with \(p(1)=A^kp(0)\), \(\tau(1)-\tau(0)=k\ne0\), put

\[
H=\int_0^1|p'|^2,\qquad V=\int_0^1\frac{\tau'^2}{1+u},\qquad q=\int_0^1 u .
\]

Energy dominates length squared. A shortest essential geodesic exists by compactness of uniformly Lipschitz loops, lower semicontinuity and stability of homotopy under small uniform changes. At constant speed it realizes equality. Hence the infimum of energies over these lifts is the squared systole.

Weighted Cauchy–Schwarz gives \(V\ge k^2/(1+q)\), with \(q\le R^2\Theta^2\le1\). Thus \(V\ge2\) if \(|k|\ge2\). If \(|k|=1\), the periodic function \(e^{-ik\theta_j r}z_j(r)\) has Fourier coefficients which acquire factors \(i(2\pi l+k\theta_j)\) for \(e^{-ik\theta_j r}z'_j(r)\), by integration by parts. Their moduli are at least \(\theta_j\). Parseval gives \(\int|z_j'|^2\ge\theta_j^2\int|z_j|^2\), so \(H\ge q\). In either case

\[
V\ge\frac1{1+H},\qquad E_0=H+V\ge1+\frac{H^2}{1+H}.
\]

**Sharp length bound.** Write \(L\) for total length and \(P\) for the length of the spherical projection. Then

\[
L^2\ge 1+\frac{P^4}{1+P^2}.
\]

Indeed \(H\ge P^2\) and \(x^2/(1+x)\) increases on the nonnegative half-line. Apply the energy estimate at constant speed. If the curve stops, use the integral of its speed plus \(\varepsilon>0\), normalized to end at one, as parameter. This bounds the new speed by \(L+\varepsilon\). Let \(\varepsilon\downarrow0\).

Every \(P\in[0,R\Theta]\) occurs with equality. Choose \(0\le\rho\le R\) with \(P=\rho\Theta\), take \(z_j(r)=\rho e^{i\Theta r}\) in a maximal-angle plane with all other complex components zero, \(w\) constant of norm \(\sqrt{R^2-\rho^2}\), and \(\tau(r)=r\). The squared speed is \(P^2+1/(1+P^2)\). In particular, \(L=1\) forces \(p\) constant.

Equality \(E_0=1\) holds precisely for vertical generators with \(Bp=0\) and \(\tau'=k=\pm1\). Such points exist in the real block. Since \(da=0\) there, constant horizontal fields are parallel along the lift. The inverse deck map returns them by \(A^{-k}\). All positive-angle planes are tangent at these points, giving the stated angles.

### The stable value

Since \(H_1=\mathbb Z\), the square of the stable norm of the generator equals \(\inf E_0/k^2\). Indeed an integral cycle splits into loops, and the triangle inequality bounds its length per absolute winding below by the infimum for loops. Conversely each loop is a cycle, and minimizing in each class gives a constant-speed geodesic.

The vertical estimate gives \(E_0/k^2\ge(1+R^2\Theta^2)^{-1}\). In a plane of maximal angle take \(z_j(r)=R e^{i\beta_k r}\), \(\tau(r)=kr\) with \(\beta_k=\arg(e^{ik\Theta})\in(-\pi,\pi]\) and all other coordinates zero. Its energy divided by \(k^2\) is exactly

\[
(1+R^2\Theta^2)^{-1}+R^2\beta_k^2/k^2 .
\]

Letting \(k\to\infty\) proves the formula.

### The first variation and a quadratic bound

Let \(U=a^{-1}\partial_\tau\), \(T=\operatorname{tr}B=2\sum_j\theta_j^2\) and \(K=(n-2)/R^2+\Theta^2\). The Koszul formula gives \(\nabla_X\partial_\tau=(X\log a)\partial_\tau\) and \(\nabla_{\partial_\tau}\partial_\tau=-a\nabla_S a\). The connection on horizontal fields is the sphere connection. For horizontal \(X\), the mixed curvature is

\[
M(X)=-\frac{\operatorname{Hess}_S a(X,X)}a
=\frac{\langle BX,X\rangle-u|X|^2/R^2}{1+u}
-\frac{3\langle Bp,X\rangle^2}{(1+u)^2}.
\]

Thus \(\operatorname{Ric}(X,X)=(n-2)|X|^2/R^2+M(X)\le K|X|^2\), with zero cross term. Removing the radial direction from the trace gives

\[
\operatorname{Ric}(U,U)=\operatorname{tr}_S M
=\frac{T-nu/R^2}{1+u}-\frac{3|Bp-up/R^2|^2}{(1+u)^2}\le T,
\]

with equality at \(Bp=0\).

Hamilton's short-time existence theorem applies ([Morgan–Tian, Theorem 3.11](https://www.claymath.org/library/monographs/cmim03c.pdf)). On a short closed interval smoothness and compactness give \(|\partial_t^2 g|\le Cg_0\) on squared velocities. For small \(0<t\le1\), set \(b=1-2Kt-Ct^2\), \(c=1-2Tt-Ct^2\), both in \([0,1]\). Every competitor satisfies

\[
E_t\ge bH+cV\ge c\left(bH+\frac1{1+H}\right)\ge c(1-(1-b)^2).
\]

The last step uses the completed square \(1/(1+H)\ge2b-b^2(1+H)\) and \(b^2\le b\). Evaluating on a fixed minimizing vertical loop gives \(s(g(t))^2\le1-2Tt+Ct^2\). Therefore

\[
\big|s(g(t))^2-(1-2Tt)\big|\le\big(C+(2K+C)^2\big)t^2 .
\]

This proves Theorem 1 without choosing minimizers at positive times. An \(o(t)\) remainder in the uniform tensor norm suffices for the same derivative.

### Why this rate is sharp

On a closed orientable manifold undo the normal holonomy rotations uniformly along a unit-speed systolic geodesic of length \(\ell\) in a parallel frame. The periodic normal fields have total derivative energy \(2\sum_j\theta_j^2/\ell\). Their nonnegative index forms bound \(\int\operatorname{Ric}(\dot\gamma,\dot\gamma)\,dr\) by this quantity. The fixed-loop squared-length derivative is at least \(-4\sum_j\theta_j^2\).

For \(F(t)=s(g(t))^2\), uniform metric comparison gives local Lipschitz continuity. Its right derivative equals the minimum fixed-loop derivative among current systoles. Each one gives an upper comparison. For the reverse choose constant-speed minimizers \(\gamma_h\) at \(t+h\) along a sequence attaining the lower right derivative. Bounded initial velocities and the geodesic equation give a \(C^1\)-convergent subsequence whose limit is a current systole. Use \(F(t+h)-F(t)\ge L_{g(t+h)}(\gamma_h)^2-L_{g(t)}(\gamma_h)^2\) and joint continuity of the fixed-curve derivative. Thus \(F'_+\ge-4m\pi^2\), also giving the integrated bound. On our product every essential class is nontorsion in homology, so \(s(g(t))\ge\operatorname{stsys}_1(g(t))\ge\operatorname{stsys}_1(g_0)\).

## The separate Calabi question

Katz also hoped that

> “the systole will be monotone under the Calabi flow on the torus”.
>
> [Katz, Poincaré prize, paragraph following the Chang reference](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html)

**Theorem 2.** There are metrics of area \(2\pi\) tending to flat in \(C^2\) on one torus with initial Calabi-flow right derivatives of the squared systole tending to \(-\infty\). Each systole falls below its starting value and later exceeds it.

On \(x\bmod1,\ y\bmod2\pi\), set \(g=e^{2f}(dx^2+dy^2)\). For integers \(k\ge1\) take \(h_k=(1-\cos ky)^2\) and

\[
f(0,y)=c_k+k^{-3}h_k,\qquad c_k=-\frac12\log\left(\frac1{2\pi}\int_0^{2\pi} e^{2k^{-3}h_k}\,dy\right).
\]

This fixes the area, \(-4k^{-3}\le c_k<0\), and \(h_k^{(j)}=O(k^j)\) for \(j\le2\). At each minimum the first three derivatives vanish and \(f_{yyyy}=6k\). Chang's equation \(f_t=\tfrac12\Delta_g\mathcal R\) with \(\mathcal R=-2e^{-2f}\Delta_*f\) gives \(f_t=-6ke^{-4c_k}=D\) there. By uniform first-order expansion and compactness, \(\min f(t)=c_k+Dt+o(t)\). Indeed every limit of minimizing points is an initial minimum, and testing any initial minimum gives the reverse bound.

Every essential loop has flat length at least one. The horizontal loop at \(y=0\) gives

\[
e^{\min f(t)}\le s(g(t))\le\int_0^1 e^{f(t,x,0)}\,dx.
\]

Both sides agree to first order, so \((s^2)'_+(0)=-12ke^{-2c_k}\to-\infty\). Chang gives subsequential convergence to zero curvature. The limiting conformal factor is harmonic and constant. Area preservation forces it to be zero. Thus \(s\to1>e^{c_k}\) along that subsequence.

## Related Work

[Ilmanen–Knopf, Lemmas 1 and 3](https://arxiv.org/abs/math/0211230) give comass control and the rotated-frame estimate. [Chow–Wan, Proposition 3.2](https://arxiv.org/abs/2608.18002v2) obtain the sharp three-dimensional bound with equality on round real projective space. Their equation (14) is the index inequality followed by the rotation calculation. Here we realize all angles on an infinite cyclic fundamental group with precise control of the stable gap.

[Chang, equations (1.2), (2.1)–(2.5) and Theorem 1.3](https://doi.org/10.1017/S0027763000025678) supplies the Calabi normalization and subsequential convergence. [Horowitz, Usadi Katz and Katz](https://arxiv.org/abs/0803.0690) prove the separate Loewner defect inequality.

## Lean verification

The [main declarations](lean/Katz.lean) verify the lifted length and energy minima, [sharp length inequality with equality examples](lean/Latitude.lean), infinite order in the product, generation on the circle, stable formula and sharp directional derivative. Lean also checks the warp derivatives, curvature expressions and [quadratic bound](lean/Quadratic.lean) under time-derivative hypotheses. The smooth quotient, identification with intrinsic systoles and Levi-Civita curvature, smooth Ricci flow existence, general index bound and Calabi argument are on paper. See the [verification guide](lean/README.md) for the precise statements, commands and dependency reports.

## AI Usage

OpenAI Dot developed the original constructions and proof. OpenAI Codex developed the sharp length estimate, quadratic bound and helix proof, revised the exposition and formalized the lifted calculation.

## AI Reviewers

A separate OpenAI Dot review examined the original proof, conventions and related work. It predates the revision.
