# Original questions

Nikliborc’s Problems 149 and 150 appear in the 1936 sequence of the Scottish Book without individual dates (Ulam 1977, 41). In Problem 149, $S_1$ is the outer and $S_2$ the inner of two closed convex surfaces tangent at $Q$, and $V_i(P)=\int_{S_i}|P-x|^{-1}\,d\sigma(x)$. The assertion is

> “Theorem: $V_1(Q)>V_2(Q)$.” *[Nikliborc, Problem 149, p. 41](https://www.osti.gov/servlets/purl/7218289#page=47)*

Problem 150 allows a continuous density in the surface potential. It asks, in paraphrase:

> If a single-layer potential is symmetric across a plane sufficiently far outside its source surface, is the surface symmetric across that plane, and must the density agree at reflected surface points? *[Nikliborc, Problem 150, p. 41 (paraphrase)](https://www.osti.gov/servlets/purl/7218289#page=47)*

We give counterexamples to both assertions of Problem 150, using a distinct reflected pair actually on the surface.

# Reversing the potential inequality

Set $Q=0$. Let $K_0$ be the ellipsoid centered at $e_3$ with semiaxes $R,R,1$, $R>2$. At its top $p=2e_3$ the outer normal is $e_3$, and both principal curvatures, with the outward-normal convention, are $1/R^2$. For the functional $$F(K)=\int_{\partial K}|x|^{-1}\,d\sigma(x),$$ a smooth normal speed $v$ supported away from $Q$ gives first variation $$F'(0)=\int_{\partial K_0} v(x)
 \left(\frac{\kappa_1+\kappa_2}{|x|}
       -\frac{x\cdot\nu(x)}{|x|^3}\right)d\sigma(x).$$ Indeed, the normal derivative of the integrand supplies the second term and the Jacobian derivative the first; tangential motion contributes an integrated tangential divergence. At $p$ the bracket equals $1/R^2-1/4<0$.

Let $h_0$ be the support function of $K_0$. Choose a smooth nonnegative nonzero $\phi$ on the unit sphere, supported in a cap of normals where the bracket is negative. The perturbed support $h_t=h_0+t\phi$ defines a smooth positively curved body $K_t$ for small $t\ge0$, since $\nabla^2 h_t+h_tI$ remains positive definite. The Gauss parametrization $X_t(u)=h_t(u)u+\nabla h_t(u)$ has normal speed $\phi$ and is unchanged near $Q$. Thus differentiation took place away from the integrable singularity, and $F(K_t)<F(K_0)$ for small $t>0$. Also $K_0\subset K_t$ by support order.

Fix such a $t$. To make the tangency unique, take $K_{t,\delta}=K_t+\delta(B+e_3)$, where $B$ is the closed unit ball. Its support is $h_t+\delta(1+u_3)$, strictly above $h_0$ except at $u=-e_3$, whose support point remains $Q$. Any common boundary point of nested bodies supplies a shared supporting plane, so this is their only contact. Finally $F(K_{t,\delta})\to F(K_t)$ as $\delta\downarrow0$. In Gauss coordinates the support point is $X_t(u)+\delta(u+e_3)$ and the area density is uniformly bounded. Near $-e_3$, the immersion $X_t$ satisfies $|X_t(u)|\ge c|u+e_3|$ for some $c>0$; for $\delta<c/2$ this gives an integrable majorant proportional to $|u+e_3|^{-1}$ on the two-dimensional sphere. Away from this pole the integrand is uniformly bounded. Dominated convergence retains the strict reversal for small $\delta>0$.

# Symmetric potential with asymmetric support and density

Now let $\mathcal R$ reflect across $\pi=\{x_3=0\}$. Perturb the unit-ball support to $h=1+t\phi$, where $\phi\ge0$ is smooth, nonzero, and supported in a compact cap in the upper hemisphere, away from the equator and the north pole. For small $t>0$, the resulting smooth positively curved body $K$ contains $B$, is unchanged below $\pi$ and near both poles, and differs from $B$ above $\pi$. Indeed the Gauss parametrization leaves all unperturbed normals fixed and all changed points strictly above $\pi$. Each lower radial segment from $0$ therefore still ends on the sphere. Where $\phi(u)>0$, the point $u\in\partial B$ belongs to $\operatorname{int}K$: any supporting plane of $K$ at $u$ would also support $B$ there with normal $u$, contradicting $h(u)>1$. In particular $K\ne\mathcal RK$.

Let $G_K$ be the Dirichlet Green function for $-\Delta$ in $\operatorname{int}K$ with pole $0$, and $f=-\partial_\nu G_K$ its Poisson kernel. The density $f$ is smooth and strictly positive. For $Y\notin K$, the harmonic measure formula applied to $x\mapsto |Y-x|^{-1}$ gives $$\int_{\partial K}\frac{f(x)}{|Y-x|}\,d\sigma(x)=|Y|^{-1}.$$ This exterior potential is symmetric across $\pi$ sufficiently far from $K$, although the surface is not.

Write $K'=\mathcal RK$ and $W=G_K-G_{K'}$. In the open upper half-ball $W$ is harmonic, extending across $0$ by cancellation of the identical Green poles. On the flat equatorial disk it vanishes by reflection. On the upper hemisphere it is nonnegative, since this hemisphere is part of $\partial K'$, and positive where the spherical boundary lies inside $K$. Thus $W>0$ in the upper half-ball by the maximum principle. At $+e_3$, both boundaries are spherical locally and $W=0$. The Hopf lemma gives $\partial_{e_3}W(+e_3)<0$, so $$f_K(+e_3)>f_{K'}(+e_3)=f_K(-e_3).$$ The two poles lie on the same surface and are exchanged by $\mathcal R$. This refutes the density assertion in its literal reflected-pair meaning.

# Related Work

Ulam’s translation reproduces both entries (Ulam 1977, 41); the second edition edited by Mauldin likewise lists both (Mauldin 2015, 249–50). The first variation of a weighted surface integral, harmonic measure and the Hopf lemma are standard inputs. The flexible-density construction uses the classical fact that harmonic measure reproduces the exterior field of a point mass. Its extra comparison is at an actual pair of distinct reflected points on the same surface. If surface symmetry is added as a hypothesis, symmetry of a smooth density does follow: the difference of the two reflected single layers vanishes in the exterior by unique continuation, hence on the boundary and in the interior, and the normal-derivative jump gives equality. We do not refute this conditional statement. Targeted searches of the exact questions and later work through December 2026 found no exact prior for these witnesses; no firstness claim is made.

# AI Usage

OpenAI Dot located the two source statements and developed the convex support-function deformation and the harmonic-measure construction, including the comparison at the two shared poles. The proof does not depend on numerical or symbolic computation.

# AI Reviewers

An independent OpenAI reviewer checked the original statements, the first variation and the unique-tangency limit, the harmonic-measure identity and the strict Hopf comparison at the reflected pair, and searched relevant recent literature.



9 S. M. Ulam, *The Scottish Book*, Los Alamos Scientific Laboratory, LA-6832, 1977, [p. 41](https://www.osti.gov/servlets/purl/7218289#page=47). R. D. Mauldin (ed.), *The Scottish Book: Mathematics from the Scottish Café*, 2nd ed., Birkhäuser, 2015, [doi:10.1007/978-3-319-22897-6](https://doi.org/10.1007/978-3-319-22897-6).







Mauldin, R. Daniel, ed. 2015. *The Scottish Book: Mathematics from the Scottish Café*. 2nd ed. Birkhäuser. <https://doi.org/10.1007/978-3-319-22897-6>.





Ulam, Stanislaw M. 1977. “The Scottish Book.” LA-6832. Los Alamos Scientific Laboratory. <https://www.osti.gov/servlets/purl/7218289#page=47>.




