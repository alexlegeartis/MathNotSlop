# The question

Write $B$ for the Euclidean unit ball of $\mathbb R^n$, $h_K$ for the
support function of $K$, and $S_j(K,\cdot)$ for its $j$th area measure,
with $j$ occurrences of $K$ and $n-1-j$ of $B$ in the mixed area
measure. For $0\le i<n$, Sun and Xiong [@sunxiong24 final section, Open
problem] define $$W_i(K)=V(K[n-i],B[i]),\qquad
 W_{i;K}(A)=\frac1n\int_A h_K\,dS_{n-1-i}(K).$$ The latter is the $i$th
cone-volume measure, of total mass $W_i(K)$. Their *Subspace
concentration conjecture* is precisely the inequality in the following
theorem.

::: theorem
**Theorem 1**. *Let $K$ be an origin-symmetric convex body in
$\mathbb R^n$, let $\xi$ be a proper linear subspace of dimension $d$,
and let $0\le i\le d$. Then $$\frac{W_{i;K}(\xi\cap S^{n-1})}{W_i(K)}
       \le \frac{d-i}{n-i}.$$ For every choice of $n,d,i$, the constant
on the right is best possible.*
:::

# Cone-quermassintegrals as projection averages

Let $m=n-i$, $\kappa_j=|B^j|$, and let $dE$ be Haar probability measure
on the Grassmannian $G(n,m)$. For $E\in G(n,m)$ write $K|E$ for the
orthogonal projection, $S(E)=S^{n-1}\cap E$, and $V_C^E$ for the
ordinary $m$-dimensional cone-volume measure of a convex body $C$ in
$E$.

We use the localized form of Kubota's formula (the corresponding
area-measure averaging formula is classical, e.g. [@schneider93
Eq. (5.3.29), p. 295]). For any convex body $K$ containing the origin in
its interior and any Borel set $A\subset S^{n-1}$,
$$W_{i;K}(A)=\frac{\kappa_n}{\kappa_m}
 \int_{G(n,m)}V^E_{K|E}(A\cap S(E))\,dE. \tag{1}$$ For completeness, the
normalization follows directly by differentiating the ordinary Kubota
formula
$$W_i(K)=\frac{\kappa_n}{\kappa_m}\int_{G(n,m)}\operatorname{vol}_m(K|E)\,dE.$$
Replace $K$ by $K+tL$ for a convex body $L$ and differentiate at
$t=0^+$, using the mixed-volume first variation:
$$\frac{m}{n}\int_{S^{n-1}}h_L\,dS_{m-1}(K)
 =\frac{\kappa_n}{\kappa_m}\int_{G(n,m)}
     \int_{S(E)}h_L\,dS^E_{K|E}\,dE.$$ Here $h_{L|E}=h_L|_{S(E)}$, and
differentiation under the integral is justified by the mixed-volume
polynomial with uniformly bounded coefficients for projections of
bounded bodies. For $m=1$ the surface area measure gives unit mass to
each endpoint normal, so the formula remains valid.

The measure kernel on the right is weakly continuous in $E$: identify
nearby subspaces by a continuous local choice of orthonormal frames and
use continuity of orthogonal projections and weak continuity of area
measures. The displayed equality therefore identifies measures, since
differences of support functions are dense in $C(S^{n-1})$ (any smooth
function becomes a support function upon addition of a sufficiently
large positive constant). Divide by $m$ and multiply the resulting
measure identity by $h_K$. The identity $h_{K|E}=h_K|_{S(E)}$ gives (1),
including on arbitrary Borel sets.

# Proof of the inequality

For almost every $E\in G(n,m)$, the subspace $F=E\cap\xi$ has dimension
$$q=m+d-n=d-i.$$ Indeed, represent a Haar-random $E$ as the span of the
columns of an $n\times m$ standard Gaussian matrix. The projection of
this matrix onto $\xi^\perp$ has rank $n-d$ almost surely, as
$m\ge n-d$. The projected body $K|E$ is centrally symmetric about zero.
The subspace concentration theorem of Böröczky, Lutwak, Yang and Zhang
[@blyz13 Theorem 5.2] yields
$$V^E_{K|E}(F\cap S(E))\le\frac{q}{m}\operatorname{vol}_m(K|E).$$ When
$q=0$ this is trivial. Integrating via (1) and the ordinary Kubota
formula gives exactly the asserted inequality. The same argument shows
that $W_{i;K}(\xi\cap S^{n-1})=0$ when $d<i$.

# Sharpness

Let $\ell=n-d$ and choose an orthonormal basis with $\xi^\perp$ spanned
by $e_1,\ldots,e_\ell$. Consider the boxes
$$K_R=\sum_{j=1}^{\ell}R[-e_j,e_j]
       +\sum_{j=\ell+1}^n[-e_j,e_j],\qquad R>0.$$ For almost every $E$,
every $m$ projected coordinate generators $v_j=\pi_E e_j$ are
independent. For an $m$-element index set $J$, put
$P_J=\sum_{j\in J}[-v_j,v_j]$. The cone-volume measure of a projected
zonotope has the decomposition $$V^E_{\sum_j\lambda_j[-v_j,v_j]}
   =\sum_{|J|=m}\left(\prod_{j\in J}\lambda_j\right)V^E_{P_J},
 \qquad \lambda_j\ge0.$$ This is a special case of the mixed cone-volume
polarization used in [@sunxiong24]. Directly, the left side is a
degree-$m$ measure-valued polynomial, by linearity of support functions
and mixed area measures. If fewer than $m$ weights are nonzero, the sum
is lower-dimensional; its nonnegative cone-volume measure (defined by
the same support-area formula) is zero because its total mass is zero.
Thus monomials involving fewer than $m$ distinct weights vanish.
Evaluating on each $m$-element coordinate subset identifies the
remaining coefficients as stated.

The leading terms in $R$ have exponent $\ell$ and come from $J$
containing all $\ell$ long generators. Of the $m$ opposite facet pairs
of such a parallelotope $P_J$, precisely the $q=m-\ell$ pairs omitting a
short generator have their normals in $E\cap\xi$: these normals are
orthogonal to every projected long generator, whereas a normal omitting
a long generator cannot be. Each opposite facet pair has cone-volume
$\operatorname{vol}_m(P_J)/m$, by the pyramid formula or affine
invariance from a cube. Hence the leading coefficient of the cone-volume
mass in $\xi$ is $q/m$ times the leading coefficient of the total
volume. These coefficients can be integrated over $E$, since the
finitely many volumes $\operatorname{vol}_m(P_J)$ are bounded by $2^m$.
The leading denominator coefficient is positive by generic independence.
Using (1) gives
$$\lim_{R\to\infty}\frac{W_{i;K_R}(\xi\cap S^{n-1})}{W_i(K_R)}
   = \frac{q}{m}=\frac{d-i}{n-i}.$$ The case $q=0$ is immediate. This
proves sharpness, without claiming a general classification of equality
cases. $\square$
