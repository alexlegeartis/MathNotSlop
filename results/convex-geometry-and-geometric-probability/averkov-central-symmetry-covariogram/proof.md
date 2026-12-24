# The question

For a bounded measurable set $A\subset\mathbb R^d$, its covariogram is
$$c_A(x)=|A\cap(A+x)|=(\mathbf{1}_A*\mathbf{1}_{-A})(x).$$ A regular
compact set is a compact set equal to the closure of its interior.
Averkov [@averkov09 Section 1, after Proposition 3] asked whether a
centrally symmetric regular compact set $K$ and an arbitrary regular
compact set $H$ with $c_K=c_H$ must coincide up to translation. His
Theorem 1 proves the finite-set case, while Corollary 2 treats finite
unions of lattice cubes when both sets are of that form. Bianchi
[@bianchi23 Section 5.2] reiterates the general continuous problem,
explicitly distinguishing it from the known centrally symmetric
convex-body case and from the case where both regular compact sets are
already known to be centrally symmetric.

::: theorem
**Theorem 1**. *Let $A,B\subset\mathbb R^d$ be bounded measurable sets
of positive volume, with $A$ centrally symmetric modulo null sets. If
$c_A=c_B$, then $B$ is a translate of $A$ modulo null sets. In
particular, a centrally symmetric regular compact set is determined
exactly, up to translations, among regular compact sets.*
:::

# Proof

Translate $A$ to its center of symmetry and translate $B$ to make its
centroid zero. Let $f=\mathbf{1}_A$, $g=\mathbf{1}_B$; then $f$ is even
and $\int xg(x)\,dx=0$. These independent translations do not change
their covariograms. Define
$$F(z)=\int_{\mathbb R^d}f(x)e^{-iz\cdot x}\,dx,\qquad
 G(z)=\int_{\mathbb R^d}g(x)e^{-iz\cdot x}\,dx.$$ Bounded support makes
both entire on $\mathbb C^d$. Taking Fourier--Laplace transforms of the
equality of covariograms gives $$F(z)^2=G(z)G(-z).
 \label{factor}$$ This convolution identity is valid for all complex $z$
by compact support and Fubini.

For real $\xi,t\in\mathbb R^d$, reality of $g$ gives
$G(-\xi-it)=\overline{G(\xi-it)}$. Thus taking absolute values in
[\[factor\]](#factor){reference-type="eqref" reference="factor"} at
$\xi+it$ yields $$|F(\xi+it)|^2=|G(\xi+it)|\,|G(\xi-it)|.
 \label{moduli}$$ The crucial observation is that the indicators satisfy
$f^2=f$ and $g^2=g$. Plancherel applied to $e^{t\cdot x}f(x)$ gives
$$\int |F(\xi+it)|^2\,\frac{d\xi}{(2\pi)^d}
 =\int e^{2t\cdot x} f(x)^2\,dx=F(2it).$$ Similarly, the squared
$L^2(d\xi/(2\pi)^d)$ norms of $G(\xi+it)$ and $G(\xi-it)$ equal $G(2it)$
and $G(-2it)$ respectively. Integrating
[\[moduli\]](#moduli){reference-type="eqref" reference="moduli"}, we
therefore have $$\begin{aligned}
 F(2it)&=\int |G(\xi+it)|\,|G(\xi-it)|\,\frac{d\xi}{(2\pi)^d}\\
 &\le \sqrt{G(2it)G(-2it)}=F(2it).
 \end{aligned}$$ The last equality follows from
[\[factor\]](#factor){reference-type="eqref" reference="factor"} and
positivity of the transforms at imaginary arguments.

Equality in Cauchy--Schwarz forces the two nonnegative $L^2$ functions
to be proportional, everywhere by continuity. Evaluating the
proportionality at $\xi=0$ gives $$\frac{|G(\xi+it)|}{G(it)}
 =\frac{|G(\xi-it)|}{G(-it)}
 \qquad(\xi,t\in\mathbb R^d).
 \label{ratio}$$ In a complex neighborhood of zero, $G$ is nonvanishing
since $G(0)=|B|>0$. Choose a local holomorphic logarithm and write
$\log G(\xi)=U(\xi)+i\theta(\xi)$ for real $\xi$ near zero, with
$\theta(0)=0$. Because the centroid of $B$ is zero,
$$\left.\partial_{t_j}\log G(it)\right|_{t=0}=0
 \quad\text{for every }j.$$ Logarithmically differentiating
[\[ratio\]](#ratio){reference-type="eqref" reference="ratio"} at $t=0$
consequently gives
$$\left.\partial_{t_j}\log|G(\xi+it)|\right|_{t=0}=0.$$ By the
Cauchy--Riemann equations in the $j$th coordinate, this is
$-\partial_{\xi_j}\theta(\xi)=0$. Hence $\theta=0$ near the real origin.
Both $G$ and $F$ are real and positive there, the latter by evenness of
$f$ and positivity at zero. Their equal Fourier moduli imply $F=G$ on a
real neighborhood of zero. For any real vector $u$, the entire functions
of one complex variable $z\mapsto F(zu)$ and $z\mapsto G(zu)$ agree on
an interval about zero. Analytic continuation yields equality at $z=1$,
i.e. $F(u)=G(u)$ for every real $u$. Fourier uniqueness implies $f=g$
almost everywhere.

If $A$ and $B$ are regular compact sets, equality almost everywhere
implies equality as sets. Indeed, if a point of $A$ is outside the
closed set $B$, a neighborhood of that point disjoint from $B$
intersects $\operatorname{int}A$, because
$A=\overline{\operatorname{int}A}$. This would give positive volume in
$A\setminus B$. The same argument with $A,B$ interchanged finishes the
proof. Empty regular compact sets are trivial. $\square$

# Scope and priority

The binary indicator identity is essential to the argument; this is not
a uniqueness theorem for arbitrary nonnegative amplitude functions.
Averkov's discrete result and his result requiring both distributions to
be symmetric remain prior special cases. Bianchi's 2023 survey
[@bianchi23 Theorems 3.1 and 5.3] also records the earlier results of
Cabo--Janssen for two centrally symmetric regular compact sets and the
centrally symmetric convex-body case. The present proof addresses the
explicitly posed general regular compact question. A targeted search for
the exact question and modern follow-up work found no matching general
continuous theorem.
