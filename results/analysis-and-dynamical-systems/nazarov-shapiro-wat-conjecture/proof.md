#### The question.

Write $C_\varphi f=f\circ\varphi$ and $Sf(z)=zf(z)$ on $H^2(\mathbb D)$. In their 2005 preprint, published in 2007, Nazarov and Shapiro conjectured:

> If $\varphi$ is neither a rotation nor the identity map, then $C_\varphi$ is weakly asymptotically Toeplitz with asymptotic symbol $\equiv0$. *[Nazarov and Shapiro (2005), p. 8](https://joelshapiro.org/Pubvit/Downloads/Toeplitzness/toeplitzness.pdf#page=8)*

They proved several cases and convergence in a weaker Cesàro sense (Nazarov and Shapiro 2007, 8). Shayya obtained additional results using a Fourier formulation (Shayya 2011); Čučković and Le still stated the unrestricted conjecture in 2014 (Čučković and Le 2014). Abi-Khuzam (2019, p. 1754, Eq. (1); published online 6 December 2018) explicitly records that pointwise convergence was still open even for the main diagonal, and proves quantitative decay bounds for arithmetic means of squared coefficients, uniformly in the diagonal offset and the starting index. These estimates are distinct from the ordinary weak operator limit proved here.



**Theorem 1**. *If $\varphi:\mathbb D\to\mathbb D$ is holomorphic and not a rotation, then $S^{*n}C_\varphi S^n$ converges to zero in the weak operator topology. More precisely, for $\varphi(0)\ne0$, the pushforward of normalized circle measure restricted to $\{|\varphi^*|=1\}$ under $\zeta\mapsto\varphi^*(\zeta)/\zeta$ is absolutely continuous with respect to circle measure.*



# Fixed point and Herglotz representation

The fixed-point equation and diagonal generating-function identity below are due to Abi-Khuzam and Shayya (2009), as explicitly recorded in Abi-Khuzam (2019), §3, p. 1759. We rederive them for completeness and then use the Herglotz representation to prove absolute continuity.

Use $dm=dt/(2\pi)$ on the circle. First assume $\varphi(0)\ne0$. For $|w|<1$, let $a(w)$ be the unique root of $a=w\varphi(a)$ in $\mathbb D$. Rouché on every $|z|=\rho$ with $|w|<\rho<1$ gives one root counted with multiplicity, necessarily simple and satisfying $|a(w)|\le|w|$. Thus $a$ is holomorphic, $a(0)=0,\ a'(0)=\varphi(0)$, and $a(w)\ne0$ for $w\ne0$. Let $d_n=[z^n]\varphi(z)^n$, with $d_0=1$. Cauchy’s formula and a uniformly convergent geometric series on $|z|=\rho$ give $$F(w)=\sum_{n\ge0}d_n w^n
     =\frac{1}{2\pi i}\int_{|z|=\rho}\frac{dz}{z-w\varphi(z)}
     =\frac1{1-w\varphi'(a(w))}
     =\frac{w a'(w)}{a(w)}.$$ At zero the formula is understood by continuation. If $0<|w|=r<1$, Schwarz–Pick gives $$|w\varphi'(a)|\le \frac{r^2-|a|^2}{r(1-|a|^2)}\le r<1,$$ because $\varphi(a)=a/w$ and $|a|^2\le r^2$. Hence $\Re F>1/2$. The Herglotz function $H=2F-1$ has $H(0)=1$, so there is a positive probability $\mu$ on the circle with $H(w)=\int(1+w\bar\zeta)/(1-w\bar\zeta)\,d\mu(\zeta)$. Thus $d_n=\int\bar\zeta^n\,d\mu$ for $n\ge1$. Integrate the logarithmic derivative, choosing the branch of $\log(1-w\bar\zeta)$ at zero, to obtain $$a(w)=\varphi(0)\,w\exp\!\left(-\int\log(1-w\bar\zeta)\,d\mu(\zeta)\right).$$ The bound $|a(w)|\le1$ rules out any mass $c>0$ at $\zeta_0$: taking $w=r\zeta_0$, the real part of the exponent is at least $c\log[1/(1-r)]-(1-c)\log2$, which diverges.

# Angular transport and the parabolic exceptional set

For $r>0$ use the explicit lift $$\theta_r(t)=\arg\varphi(0)+t-\int\arg(1-re^{it}\bar\zeta)\,d\mu(\zeta),$$ where the fixed initial argument is any real argument and $\arg(1-re^{it}\bar\zeta)\in(-\pi/2,\pi/2)$. Thus $e^{i\theta_r(t)}=a(re^{it})/|a(re^{it})|$ and $\theta_r'(t)=\Re F(re^{it})=(1+\Re H(re^{it}))/2$. By absence of atoms, the explicit lift converges for each t by dominated convergence (only $\zeta=e^{it}$ can be exceptional in the integrand), and Poisson approximation to $\mu$ gives, for $u<v<u+2\pi$, $$\theta(v)-\theta(u)=\frac{v-u}{2}+\pi\mu(\{e^{it}:u<t<v\}).$$ Here $\Re H(re^{it})dt/(2\pi)$ converges weakly to $\mu$, so intervals have convergence by no endpoint atoms. Consequently the limiting lift is continuous, strictly increasing, advances by $2\pi$ per turn, and gives a circular homeomorphism $\Theta(e^{it})=e^{i\theta(t)}$. For every Borel $B\subset\mathbb T$, by the arc identity and uniqueness of finite measures, $$m(\Theta(B))=\tfrac12 m(B)+\tfrac12\mu(B). \tag{*}$$ In particular $\Theta(B)$ is Borel.

Let $\mu_s$ be the singular part relative to $m$. At $\mu_s$-almost every $\omega$, $\Re F(r\omega)\to+\infty$. Indeed the symmetric interval differentiation theorem for $dm$ relative to $d\mu$ implies $m(I_h)/\mu(I_h)\to0$ at $\mu_s$-almost every point, and the Poisson kernel at $r=1-h$ is bounded below by $c/h$ on $I_h$; this gives the full radial divergence. Take a Borel $m$-null subset $B$ of this divergence set with $\mu(B)=\mu_s(\mathbb T)$, using a null carrier for $\mu_s$.

Fix $\omega\in B$ and put $\psi=\omega\varphi$, $x_r=a(r\omega)$. Then $\psi(x_r)=x_r/r$. If $\psi$ has an interior fixed point $x_*$, then $\psi'(x_*)\ne1$ by Schwarz’s lemma after conjugating to the origin (identity is excluded by $\varphi(0)\ne0$); the derivative can be unimodular but cannot be 1. The implicit function theorem extends $a(r\omega)$ to $r=1$ at $x_*$: the branch remains inside the disk for real r close to 1, hence is the unique fixed point there already identified. The denominator $1-r\psi'(x_r)$ then has nonzero limit, contrary to radial divergence of F.

When no interior fixed point exists, Denjoy–Wolff and the Julia–Carathéodory theorem give a boundary fixed point $\eta$ in the angular sense, with angular derivative $\kappa\in(0,1]$, and the Julia inequality. Rotate $\eta$ to $1$, conjugating $\psi$ by that rotation (its derivative at the boundary point remains $\kappa$) and still writing $x_r$ for the rotated fixed point. Then the Julia inequality at $x_r$, where $\psi(x_r)=x_r/r$, is $$|r-x_r|^2(1-|x_r|^2)
    \le \kappa\,|1-x_r|^2(r^2-|x_r|^2).$$ Here $|x_r|<r$ since the symbol maps into the open disk, so the inequality applies without zero denominators. Dropping $\kappa\le1$ on the right, expanding and cancelling $2(1-r)>0$ gives $\Re x_r\ge |x_r|^2(1+r)/(r+|x_r|^2)$. There is no interior cluster point (it would be an interior fixed point), so $|x_r|\to1$, and the inequality yields $x_r\to1$, i.e. convergence to $\eta$ before rotation. Thus $\eta=\Theta(\omega)$ from the angular lift. If $\kappa<1$, the same Julia inequality and $r^2-|x_r|^2\le1-|x_r|^2$ give $|r-x_r|\le\sqrt\kappa\,|1-x_r|$; hence $|1-x_r|\le (1-r)/(1-\sqrt\kappa)$. Since $1-|x_r|\ge1-r$, the approach is nontangential. Julia–Carathéodory then gives $\psi'(x_r)\to\kappa$ (before or after rotation); $F(r\omega)=1/(1-r\psi'(x_r))$ stays bounded. This is again impossible on B.

So $\kappa=1$ on B. In original coordinates at $\eta=\Theta(\omega)$, the angular limits are $\omega\varphi(\eta)=\eta$ and $\omega\varphi'(\eta)=1$. The analytic function $f(z)=z\varphi'(z)-\varphi(z)$ therefore has angular limit zero at every point of $\Theta(B)$. If $\mu_s\ne0$, (\*) says that $\Theta(B)$ has positive Lebesgue measure. The Lusin–Privalov angular uniqueness theorem (Lusin and Priwaloff 1925, Chap. II, §§14–16; see also Dolzhenko and Tumarkin 1985), for arbitrary analytic functions (not the false unrestricted statement with radial limits), forces $f\equiv0$, contradicting $f(0)=-\varphi(0)\ne0$. Thus $\mu\ll m$.

# From diagonal to every matrix coefficient

Let $v(\zeta)=\varphi^*(\zeta)\bar\zeta$ on the circle, defined almost everywhere using Fatou radial boundary values; $|v|\le1$. For each $\zeta$, take the harmonic probability on the circle based at $\overline{v(\zeta)}$ if $|v|<1$, or the point mass there if $|v|=1$. Its moments against $\bar\xi^{\,n}$ are $v(\zeta)^n$ by the Poisson formula. Averaging over $m(d\zeta)$ produces exactly $\mu$: the positive probability moments agree for all $n\ge1$ with $d_n=\int v^n\,dm$ by Cauchy’s formula at the boundary (or dominated radial convergence), then by conjugation for $n<0$, and at n=0. Thus the pushforward of $m|_E$ under $\zeta\mapsto\overline{v(\zeta)}$ for $E=\{|v|=1\}$ is dominated by $\mu\ll m$. This is stronger than diagonal Rajchman decay. For all $j,k\ge0$, $$\langle S^{*n}C_\varphi S^n z^j,z^k\rangle
   = \int v(\zeta)^n\varphi^*(\zeta)^j\bar\zeta^k\,dm(\zeta).$$ The part on $E^c$ tends to zero by dominated convergence; on E it is a Fourier coefficient of the pushforward of a bounded complex weight on $m|_E$, absolutely continuous since the positive pushforward is. Thus it tends to zero by Riemann–Lebesgue. Monomials span densely and the operators are uniformly bounded by $\|C_\varphi\|$, by Littlewood subordination for disk self-maps. Therefore weak convergence holds on all of $H^2$.

If $\varphi(0)=0$, then $v(z)=\varphi(z)/z$ is bounded by 1. For a nonrotation it has $|v(z)|<1$ at every interior point, so $v^n\varphi^j$ tends locally to 0 uniformly there; its fixed Taylor coefficient at k vanishes in the limit and equals the displayed matrix element, yielding the same weak conclusion. A constant of modulus one lies outside the class of disk self-maps and does not define a bounded composition operator on the Hardy space. For rotations $\varphi(z)=az$, $|a|=1$, the conjugates are $a^n C_\varphi$, so the identity is the sole rotation with a weak limit (nonzero), the others have no weak limit.

# AI Usage

OpenAI Dot developed the proof ruling out singular mass by angular transport, using a Herglotz representation of the known fixed-point generating-function identity.

# AI Reviewers

A separate AI reviewer checked the full argument, including the boundary derivative and the passage from moments to weak operator convergence. No computer-assisted or Lean verification is used.





Abi-Khuzam, Faruk F. 2019. “Decay estimates for the arithmetic means of coefficients connected with composition operators.” *Analysis and Mathematical Physics* 9: 1753–1760. Published online 6 December 2018. <https://doi.org/10.1007/s13324-018-0272-2>.

Lusin, N., and J. Priwaloff. 1925. “Sur l’unicité et la multiplicité des fonctions analytiques.” *Annales scientifiques de l’École Normale Supérieure*, 3e série, 42: 143–191. <https://doi.org/10.24033/asens.763>.

Čučković, Željko, and Trieu Le. 2014. “Toeplitzness of Composition Operators in Several Variables.” *Complex Variables and Elliptic Equations* 59 (10): 1351–62. <https://doi.org/10.1080/17476933.2013.836189>.





Dolzhenko, E. P., and G. Ts. Tumarkin. 1985. “N. N. Luzin and the Theory of Boundary Properties of Analytic Functions.” *Russian Mathematical Surveys* 40 (3): 79–95. <https://doi.org/10.1070/RM1985v040n03ABEH003589>.





Nazarov, Fedor, and Joel H. Shapiro. 2007. “On the Toeplitzness of Composition Operators.” *Complex Variables and Elliptic Equations* 52 (2–3): 193–210. <https://doi.org/10.1080/17476930601065342>.





Shayya, Bassam. 2011. “The WAT Conjecture on the Torus.” *Proceedings of the American Mathematical Society* 139 (10): 3633–43. <https://www.jstor.org/stable/41291927>.




