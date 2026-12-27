# Quadratically many rectangular pseudospectral components (2004)

We construct real rectangular pencils with at least m times the integer part of m/2 connected components of a two-norm pseudospectrum. This answers both questions of Burke, Lewis and Overton (2004), including the failure of every subquadratic universal bound. The construction splits simultaneously tuned concentric radial minima using a cyclic perturbation.

<div class="theorem">

For every $m\ge4$, there exist real $m\times m$ matrices $A,B$, with $B$ invertible, and $\varepsilon>0$, such that $\Lambda_\varepsilon=\{z\in\mathbb C:\sigma_{\min}([A-zI,B])\le\varepsilon\}$ has at least $m\lfloor m/2\rfloor$ connected components. The same holds for the open pseudospectrum.

</div>

# Concentric radial minima

Let $k=\lfloor m/2\rfloor$ and let $C(s)$ be diagonal with the pair $j^2+s_j,j^2+s_j$ for $1\le j\le k$, plus an extra $(k+1)^2$ entry if $m$ is odd. Let $T_\eta$ be upper bidiagonal with superdiagonal entries $2j$ in positions $2j-1$, and $\eta$ in the even positions. Set $$H_0(z)=|z|^2I+C(s)-zT_\eta-\bar zT_\eta^T.$$ For $z=re^{i\theta}$, conjugation by $U_\theta=\operatorname{diag}(1,e^{-i\theta},\ldots,e^{-i(m-1)\theta})$ gives the real tridiagonal matrix $J(r)=r^2I+C(s)-r(T_\eta+T_\eta^T)$. At $\eta=0,s=0$ its pair blocks have eigenvalues $(r-j)^2,(r+j)^2$, with an extra positive scalar if necessary. Its smallest eigenvalue is nonnegative, vanishing exactly at $r=j$, each zero simple.

Let $\ell_j(r;s,\eta)$ be the analytic simple eigenvalue branch near $(j,0,0)$, equal to $(r-j)^2+s_j$ when $\eta=0$. Solve simultaneously for $s(\eta)$ and $\rho_j(\eta)$ so that $$\ell_j(\rho_j;s,\eta)=0,\qquad \partial_r\ell_j(\rho_j;s,\eta)=0.$$ At $\eta=0$ the Jacobian in $(s,\rho)$ is block diagonal with blocks $I_k,2I_k$. The implicit function theorem supplies the desired parameters for small $\eta$. Choose disjoint positive compact intervals $I_j$ around radii $j$; for sufficiently small $\eta$, the branches remain simple lowest eigenvalues on each $I_j$, with second derivative at least one. Thus $\lambda_{\min}J(r)\ge(r-\rho_j)^2/2$ on $I_j$, with zero at $\rho_j$ in its interior. Positivity on the compact complement and the domination of $r^2I$ for large $r$ give positivity elsewhere. Fix a sufficiently small $\eta>0$ and $s=s(\eta)$.

For $r>0$, $J(r)$ is irreducible real symmetric tridiagonal with negative off-diagonal entries. The Perron–Frobenius theorem applied to a suitably shifted $-J(r)$ gives its normalized strictly positive lowest eigenvector $v(r)$. It varies continuously, so $rv_1(r)v_m(r)$ has a positive minimum on each $I_j$.

# Angular splitting

Set $T=T_\eta+\delta E_{m1}$, with $\delta>0$ sufficiently small, and let $H_\delta$ be the same Hermitian pencil with $T$ in place of $T_\eta$. Gauging as before yields $$U_\theta^*H_\delta(re^{i\theta})U_\theta
 =J(r)-\delta r(e^{im\theta}E_{m1}+e^{-im\theta}E_{1m}).$$ Its derivative of the continuing lowest eigenvalue at $\delta=0$ is $-2rv_1(r)v_m(r)\cos(m\theta)$. The gap to the second eigenvalue is positive uniformly on the compact intervals; derivative continuity gives a uniform first-order expansion. Along the radial barrier angles $\theta=(2h+1)\pi/m$, the derivative is uniformly positive on each $I_j$ and the original eigenvalue is nonnegative. At center angles $\theta=2h\pi/m$ and radii $\rho_j$, the derivative is strictly negative and the original eigenvalue is zero. For small fixed $\delta>0$ all barrier segments thus have positive lowest eigenvalue, and each center point has negative lowest eigenvalue. The boundary circles at the endpoints of $I_j$ remain positive uniformly by their prior positive margin.

The $k$ annuli are divided into $m$ sectors each, separated by those barrier segments and boundary circles. The portions of the closed sublevel set $\{\lambda_{\min}H_\delta\le0\}$ inside the sector interiors are relatively open and closed, since their boundaries are disjoint from the set. Each contains at least one center point. Consequently there are at least $mk$ connected components; the same reasoning works for the strict sublevel set.

# Realization as a rectangular pencil

Let $A=T^T$. Choose $\varepsilon$ so large that $C(s)+\varepsilon^2I-AA^T$ is positive definite, and take $B$ its real positive definite square root. Direct multiplication gives $$[A-zI,B][A-zI,B]^*=H_\delta(z)+\varepsilon^2I.$$ The squared least singular value is the lowest eigenvalue of this product. This proves the theorem, with $B$ invertible. For $m\ge4$, the bound exceeds $m$; and the upper bound $2m^2-m+1$ in the note added in proof of  yields worst-case order $\Theta(m^2)$.

# Related work and scope

Burke, Lewis and Overton  established the quadratic upper bound and explicitly asked both questions on p. 360. Their numerical approach sought equal isolated minima; the present analytic construction tunes radial minima by the implicit function theorem and splits each into angular sectors. This determines asymptotic order, not the exact optimal leading coefficient or component count. Earlier foundational work on rectangular pseudospectra  and the source’s upper bound are credited. No matching quadratic lower construction was identified in the current literature and catalogue check.

## AI Usage

OpenAI Dot developed the concentric radial-minimum and cyclic angular splitting mechanism, verified the analytic tuning, and prepared the proof.

## AI Reviewers

Independent OpenAI Dot review checked both original questions, the Jacobian, simple eigenvalue perturbation, barrier separation, and exact Gram realization.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
