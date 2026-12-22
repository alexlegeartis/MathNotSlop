# Original question

Brunner’s question (Brunner 1999), reproduced as Problem 1.1 in (Liu et al. 2011, 2), asks for the stability range of the uniform-mesh piecewise-constant collocation method for the first-kind Abel equation. We use the reproduced formulation, and specify the solution regularity because it changes the endpoint answer.

# Result

Fix $T>0$, $0\le\alpha<1$, $\beta=1-\alpha$, and $0<c\le1$. Given $g(t)=\int_0^t(t-s)^{-\alpha}y(s)\,ds$, let $Y_l$ be the constant on cell $l$ of width $h=T/(n+1)$, obtained by enforcing the equation at $(l+c)h$, $0\le l\le n$. Set $c_*=1/2$ if $\alpha=0$. Otherwise $c_*$ is the unique zero in $(0,1/2)$ of $$F_\beta(c)=\int_0^\infty \left(1-\frac{2e^{-ct}}{1+e^{-t}}\right)t^{-1-\beta}\,dt.$$ The dimensionless Toeplitz section inverses are uniformly bounded in both $\ell^1$ and $\ell^\infty$ exactly when $c>c_*$. There the piecewise-constant solution converges uniformly with error at most $C\omega_y(h)$ for every continuous $y$. At $c=c_*$ every bounded-variation exact $y$ has bounded discretizations, but one continuous exact $y$ has unbounded discretizations. Below $c_*$, one smooth exact $y$, with $y$ and $g$ both flat at zero, has unbounded discretizations.

#### Symbol.

For $0\le u\le1$, set $b_q(u)=\beta(q+c-u)^{-\alpha}$ where $q+c-u>0$, and zero otherwise. For $\alpha=0$ this is the indicator of $q+c>u$. Its mean $a_q$ is $c^\beta$ for $q=0$ and $(q+c)^\beta-(q-1+c)^\beta$ for $q\ge1$. The design matrix after division by $h^\beta/\beta$ is the triangular Toeplitz section of $A(z)=\sum_{q\ge0}a_qz^q$. If $0<\beta<1$, the elementary Laplace integral for $x^\beta$ gives $$A(z)=c^\beta+C_\beta z\int_0^\infty
 \frac{e^{-ct}(1-e^{-t})}{1-e^{-t}z}\,t^{-1-\beta}\,dt,\qquad
 C_\beta=\frac{\beta}{\Gamma(1-\beta)}.$$ The integral is analytic off $[1,\infty)$ by local domination. The imaginary part has the strict sign of $\operatorname{Im}z$ off the real axis, since this holds for $z/(1-rz)$ when $r=e^{-t}$. Also $A$ is strictly increasing on $(-\infty,1)$. A real zero, if present, is negative and simple; it belongs to $[-1,0)$ exactly when $A(-1)\le0$. Combining the two Laplace terms gives $A(-1)=C_\beta F_\beta(c)$. The latter integral is continuous for $0\le c\le1/2$ by dominated convergence and strictly increasing. At $c=0$ its bracket equals $-\tanh(t/2)$; at $c=1/2$ it equals $1-1/\cosh(t/2)$. This proves the claimed threshold. For $\beta=1$, $A(z)=c+z/(1-z)$ gives the same conclusions with threshold $1/2$. The nonnegative coefficients and their telescoping sums give $A(r)\to\infty$ as $r\uparrow1$.

#### Inverse.

Write $r_m=[z^m]1/A(z)$. For $0<\beta<1$, $-1/A$ is a Pick function. By the Herglotz representation and its real-analytic support criterion, its representing measure is supported on $[1,\infty)$ and possibly at the simple negative zero of $A$. Remove the latter atom if present. For the remaining part, the coefficient of order $m\ge1$ is $$b\mathbf 1_{m=1}+\int_{[1,\infty)}t^{-m-1}\,d\sigma(t)\ge0$$ where $b\ge0$. Their sum is finite by monotone convergence along $r\uparrow1$: $-1/A(r)\to0$ and the removed term has a finite limit there. Thus $r\in\ell^1$ when $c>c_*$ (the atom, if any, then gives a summable geometric sequence). If $c\le c_*$, write $r_m=\kappa z_*^{-m}+s_m$, where $z_*\in[-1,0)$ is the simple zero, $\kappa\ne0$, and $s\in\ell^1$. For $\beta=1$ these conclusions follow directly from the rational inverse. Both section norms equal $\sum_{m=0}^n|r_m|$, which proves the inverse assertion.

#### Data from exact solutions.

Put $e_q=b_q-a_q$. These functions have mean zero, and $\sum_q\|e_q\|_1<\infty$: the first term is integrable and the variation of $b_q$ is $O(q^{-1-\alpha})$ for $q\ge2$ if $\alpha>0$; for $\alpha=0$, all $e_q$ with $q\ge1$ vanish. Inverting the triangular convolution gives $$Y_j=\sum_{l=0}^j\int_0^1 B_{j-l}(u)y((l+u)h)\,du,\qquad
 B_m=\mathbf1_{m=0}+\sum_{q=0}^m r_{m-q}e_q .$$ In particular $\int B_m=\mathbf1_{m=0}$. If $c>c_*$, summability of the convolution bounds $\sum_m\|B_m\|_1$ uniformly. Subtracting $y(lh)$ within each integral gives the error bound.

If $c\le c_*$, then $$z_*^m B_m\longrightarrow\kappa E
 \quad\text{in }L^1(0,1),\qquad E=\sum_{q\ge0}z_*^q e_q .$$ Indeed the $s*e$ remainder is summable. The limit is nonzero: for $\alpha>0$ only the first term has a singularity at $u=c$ from the left (the $q\ge1$ terms are uniformly bounded in a neighborhood); for $\alpha=0$ it is the nonzero centered indicator $e_0$. The norm of the last-row functional on $C[0,T]$ equals $\sum_{m=0}^n\|B_m\|_1$, the total variation of its cellwise density. These norms diverge, so uniform boundedness gives one continuous exact $y$ with unbounded outputs.

At equality the oscillating geometric term is bounded, so $\sup_m\|B_m\|_1<\infty$. Subtracting $y(lh)$ and bounding the cell oscillation by its total variation now gives $|Y_j-y(jh)|\le C\operatorname{Var}_{[0,T]}y$. Below threshold choose $\psi\in C_c^\infty(0,1)$ with $\int E\psi\ne0$. For every fixed $k$, the test sequence $y_n(t)=h^k\psi(t/h)$, extended by zero, is bounded in the first $k$ uniform derivative seminorms, but its last output grows as a nonzero constant in magnitude times $h^k|z_*|^{-n}$. Thus the output functionals are not equicontinuous on the Fréchet space of smooth functions flat at zero. Uniform boundedness there gives a single smooth flat $y$ with unbounded outputs. Its Abel integral is smooth and flat too, since derivatives commute with the fractional integral for such $y$.

# Related Work

Liu, McKee, Yuan and Yuan (Liu et al. 2011, sec. 4) give sufficient stability ranges using inverse bounds and distinguish the classical integer-order endpoint from bounded inversion. Ford, Savostyanov and Zamarashkin (Ford, Savostyanov, and Zamarashkin 2014) study decay of triangular Toeplitz inverses and discuss the earlier sufficient bounds for Brunner’s problem. The exact negative-zero criterion and the centered actual-data analysis above distinguish the different endpoint statements. We do not make a claim about higher-degree methods or general Volterra kernels.

# AI Usage

OpenAI Dot developed the Pick-function argument for the reciprocal symbol and the centered cell-kernel proof of the regularity-dependent endpoint. No numerical certificate was used.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the mathematical derivation and the scope of the historical attribution.





Brunner, Hermann. 1999. “On Systems of Volterra Difference Equations Associated with Collocation Methods for Weakly Singular Volterra Integral Equations.” In *New Developments in Difference Equations and Applications*, 75–92. <https://doi.org/10.1201/9780203745854-7>.





Ford, N. J., D. V. Savostyanov, and N. L. Zamarashkin. 2014. “On the Decay of the Elements of Inverse Triangular Toeplitz Matrices.” *SIAM Journal on Matrix Analysis and Applications*. <https://doi.org/10.1137/130931734>.





Liu, X., S. McKee, J. Y. Yuan, and Y. X. Yuan. 2011. “Uniform Bounds on the 1-Norm of the Inverse of Lower Triangular Toeplitz Matrices.” *Linear Algebra and Its Applications* 435: 1157–70. <https://doi.org/10.1016/j.laa.2011.02.044>.




