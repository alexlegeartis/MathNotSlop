> How far can the regular-norm hypothesis be relaxed while still ensuring that the numerical positive cone generates the Hermitian space?
>
> [Original question](https://www.researchgate.net/profile/Mohammad-Mursaleen/publication/266359399_Cones_in_Banach_algebras/links/5475ce090cf245eb43710c73/Cones-in-Banach-algebras.pdf#page=4)

# Definitions and result

The original spatial numerical range is $$V_A(a)=\{\phi(ax):x\in A,\ \|x\|=\|\phi\|=\phi(x)=1,\ \phi\in A^*\}.$$ It defines the Hermitian space $H(A)=\{a:V_A(a)\subset\mathbb R\}$ and the positive cone $K(A)=\{a:V_A(a)\subset[0,\infty)\}$. Its regular-norm assumption means $$\|a\|=\sup_{\|x\|\le1}\|ax\|.$$ We construct a commutative separable semisimple complex non-unital Banach algebra satisfying this identity and having a contractive two-sided sequential approximate identity, but $$H(A)=\mathbb R h,\quad h\ne0,\qquad K(A)=\{0\}.$$ Thus $K(A)-K(A)\ne H(A)$ even without relaxing regularity.

# The multiplier algebra

Let $\omega=(1,\sqrt2)$ and define $\gamma_j=(p_j,q_j)\in\mathbb Z^2$ by $$p_j+\sqrt2q_j=(1-\sqrt2)^j,\qquad j\ge0.$$ Then $\gamma_0=(1,0)$, $\gamma_1=(1,-1)$, and $$\gamma_{j+2}=2\gamma_{j+1}+\gamma_j.
 \tag{1}$$ The first coordinates are positive, and strictly increase from index $1$ onward. The $\gamma_j$ are distinct, and the set of their negatives is disjoint. Let $F=\{\pm\gamma_j:j\ge0\}$ and let $X$ be the closed complex span in $C(\mathbb T^2)$ of the characters $\chi_\gamma(x)=e^{i\gamma\cdot x}$, $\gamma\in F$. Use the supremum norm, with normalized Haar measure for Fourier coefficients. Each projection $$E_\gamma f=\widehat f(\gamma)\chi_\gamma$$ has norm one, and $E_\gamma E_\nu=\delta_{\gamma\nu}E_\gamma$. Let $A$ be the operator-norm closure of the finite span of these projections in $\mathcal B(X)$. This is a separable commutative Banach algebra.

Every $a\in A$ is a diagonal multiplier $a\chi_\gamma=a_\gamma\chi_\gamma$. The coefficient functionals are continuous multiplicative functionals, separate $A$ by density, and satisfy $|a_\gamma|\le\|a\|$. Consequently $A$ is semisimple. Moreover $(a_\gamma)_{\gamma\in F}\in c_0(F)$, because $a$ is an operator-norm limit of finite-support multipliers. There is no identity in $A$, which would necessarily have all coefficients one.

The product of two normalized Fejér kernels induces a contraction $e_N$ on $X$ whose coefficient at $(p,q)$ is $$(1-|p|/(N+1))_+(1-|q|/(N+1))_+.$$ Only finitely many coefficients are nonzero, so $e_N\in A$. They tend to one at each fixed frequency; hence $e_N\to I_X$ strongly by the uniform norm bound and density. For each finite-support multiplier $b$ we also have $\|be_N-b\|\to0$. Density in $A$ and contractivity give the same convergence for every $a\in A$. Commutativity gives the other side. Finally $$\|a\|=\lim_N\|ae_N\|
 \le\sup_{\|x\|_A\le1}\|ax\|\le\|a\|,$$ which proves regularity precisely in the original definition.

# Hermitian multipliers and phases

For a bounded operator $S$ on any complex Banach space $Y$, its spatial numerical range is real if and only if $e^{itS}$ is an isometry for every real $t$. Here is a short proof of the classical characterization. Suppose the range is real. For $y(t)=e^{itS}y_0\ne0$, choose a norming functional $\phi_t$ with $\|\phi_t\|=1$ and $\phi_t(y(t))=\|y(t)\|$. The definition implies $\Re\phi_t(iSy(t))=0$. Thus the locally Lipschitz function $g(t)=\|y(t)\|$ satisfies $$g(t+h)\ge\Re\phi_t(y(t+h))=g(t)+o(|h|).$$ At every differentiability point its derivative is zero, using both signs of $h$. Absolute continuity proves constancy. Conversely, for $\|y\|=\|\phi\|=\phi(y)=1$, the function $\Re\phi(e^{itS}y)$ has maximum at $t=0$ if the exponential is isometric; differentiation gives real $\phi(Sy)$.

Apply this to $Y=A$ and $S=L_a$, left multiplication by $a$. The range is exactly $V_A(a)$. If $a\in H(A)$, then $$\|e^{ita}e_N\|_{\mathcal B(X)}
 =\|e^{itL_a}e_N\|_A=\|e_N\|_A\le1 .$$ The exponential on the left is computed in the unital algebra $\mathcal B(X)$, not a prescribed unitization of $A$. Strong convergence of $e_N$ gives $\|e^{ita}\|_{\mathcal B(X)}\le1$; the same bound at $-t$ supplies the inverse. Therefore $e^{ita}$ is an isometry on $X$. Conversely such isometries imply $\|e^{ita}b\|=\|b\|$ for every $b\in A$, so the characterization for $L_a$ proves $a\in H(A)$.

Also $a_\gamma\in V_A(a)$: take $x=E_\gamma$ and any norming functional $\phi$ on this norm-one element, since $aE_\gamma=a_\gamma E_\gamma$. In particular Hermitian coefficients are real and positive coefficients nonnegative.

For a finite set $J\subset F$, $\|\sum_{\gamma\in J}\chi_\gamma\|_\infty=|J|$. If $a\in H(A)$, the isometry just proved gives $$\left\|\sum_{\gamma\in J}e^{ita_\gamma}\chi_\gamma\right\|_\infty=|J|\qquad(t\in\mathbb R).$$ Compactness of the torus provides a maximizer $x(t,J)$. All summands have unit modulus, so they have a common phase $\zeta(t,J)$. For any integers $m_\gamma$ satisfying $$\sum_{\gamma\in J}m_\gamma=0,\qquad
 \sum_{\gamma\in J}m_\gamma\gamma=0,$$ multiplying the phase equalities to the corresponding integer powers gives $$e^{it\sum_{\gamma\in J}m_\gamma a_\gamma}=1\qquad(t\in\mathbb R).$$ Since this holds for every $t$, $\sum_\gamma m_\gamma a_\gamma=0$. This argument uses only finite character sums in $X$, not the full space $C(\mathbb T^2)$.

In particular the sum $a_{\gamma_j}+a_{-\gamma_j}$ is independent of $j$, using the affine relation formed by two opposite pairs. As the coefficients are in $c_0(F)$, this sum is zero. Thus every $a\in K(A)$ has all coefficients zero, proving $K(A)=\{0\}$.

# Exact Hermitian space

The operator $$h=\sum_{\gamma\in F}(\omega\cdot\gamma)E_\gamma$$ belongs to $A$, since $\sum_{\gamma\in F}|\omega\cdot\gamma|=2\sum_{j\ge0}(\sqrt2-1)^j<\infty$. It is nonzero and $e^{ith}$ acts on the characters exactly as translation by $t\omega$ on the torus. Translations preserve $X$ and are isometric, so $h\in H(A)$.

The affine relation $\gamma_{j+2}-2\gamma_{j+1}+(-\gamma_j)=0$ from (1) gives $$a_{\gamma_{j+2}}=2a_{\gamma_{j+1}}+a_{\gamma_j}$$ for every Hermitian $a$, by the pair cancellation. Its real solutions are $a_{\gamma_j}=u(1+\sqrt2)^j+v(1-\sqrt2)^j$. The $c_0$ condition forces $u=0$, so $a=vh$ by coefficient separation. Conversely every real multiple of $h$ is Hermitian. This proves the claimed exact description.

# Related Work

The final generation step in the proof of Theorem 2.1 of (Gaur and Mursaleen 1997) assumes that a difference of numerically positive elements in a unitization yields a difference of positive ideal components. That implication does not hold. For example, in the operator-norm unitization of our algebra, large $RI_X+h$ and $RI_X$ are numerically positive (every state evaluates $h$ to a bounded real number), but their ideal components are $h$ and $0$, of which $h$ is not positive in $A$. Our example does not invalidate earlier correct spatial numerical-range identifications of Gaur and Husain (Gaur and Husain 1989), whose Proposition 3.2 and Theorem 3.7 use the regular operator-norm unitization; their Remark 3.8 explicitly distinguishes it from the $\ell_1$ unitization. The generation claim is a separate issue. The numerical-range exponential characterization and Fejér kernels are classical; the essential new construction combines a decaying irrational translation frequency with affine phase rigidity. We have not located an earlier exact answer to Remark 2.1 in the sources checked, but do not assert absolute priority. No claim concerns the standard positive decomposition in $C^*$-algebras.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot independently developed the multiplier construction, affine-relation argument, and complete proof, and prepared this note. Primary-source definitions and related literature were checked. No Lean formalization is claimed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the exact primary statement and invalid unitization step, the regular algebra and Fejér approximate identity, numerical-range exponential transfer, all affine phase relations, and the exact recurrence classification. The mathematical review passed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-gaurhusain1989 .csl-entry}
Gaur, A. K., and T. Husain. 1989. "Spatial Numerical Ranges of Elements of Banach Algebras." *International Journal of Mathematics and Mathematical Sciences* 12: 633--40. <https://doi.org/10.1155/S0161171289000785>.
:::

::: {#ref-gaurmursaleen1997 .csl-entry}
Gaur, A. K., and Mursaleen. 1997. "Cones in Banach Algebras." *Kyungpook Mathematical Journal* 37 (2): 221--26. <https://www.researchgate.net/publication/266359399_Cones_in_Banach_algebras>.
:::
:::
