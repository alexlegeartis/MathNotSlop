::: slopquestion
Do $\operatorname{MUL}(p,A)$ and $\operatorname{MUL}(p,A_\tau)$ have asymptotically the same spectra, or at least the same spectral radii?
:::

#### A common variational formula.

Let $A$ be real symmetric positive definite, $p$ have full column rank, $M\ge\lambda_{\max}(A)$, $S=I-A/M$, and $$Q=I-p(p^TAp)^{-1}p^TA,\qquad L_\nu=QS^\nu .$$ This is the source's two-grid iteration with $\nu$ pre-smoothing sweeps and exact coarse solve. In the $A$-inner product, $Q$ is the orthogonal projection onto $X=\ker(p^TA)$, and $S$ is self-adjoint positive semidefinite. The restriction of $QS^\nu$ to $X$ is therefore self-adjoint positive semidefinite in this inner product. The remaining eigenvalues are zero, since the range lies in $X$. With $Y=\ker p^T$ and $y=Ax$, the extremal eigenvalue is $$\rho(L_\nu)=\max_{0\ne y\in Y}
 \frac{y^TA^{-1}S^\nu y}{y^TA^{-1}y}.$$ In particular, writing $\Lambda(A)=\max_{0\ne y\in Y} y^TA^{-1}y/\|y\|^2$, we have $$\rho(L_1)=1-\frac{1}{M\Lambda(A)},\qquad
 \rho(L_2)\ge\rho(L_1)^2.$$ The latter inequality is Cauchy--Schwarz applied to $Sx$ and $x$ in the $A$-inner product.

#### The Toeplitz and sine-algebra pair.

Let $n=2m+1\ge5$, $H$ be the path adjacency (ones on the adjacent off-diagonals), and $E=[e_2,e_4,\ldots,e_{2m}]$ be the even-coordinate injection. Put $p=(2I+H)E$. This is precisely the standard tridiagonal prolongation from the source; it has full rank because $2I+H$ is invertible. For $t\ge0$ set $$A_t=T_n(6+t,-2,-1),\qquad
 B_t=A_t+e_1e_1^T+e_ne_n^T=(8+t)I-2H-H^2.$$ Here $T_n$ denotes the symmetric Toeplitz matrix with the listed first-row entries and zeros thereafter. Both matrices have symbol $$a_t(\theta)=8+t-4\cos\theta-4\cos^2\theta,\quad M=9+t.$$ The Toeplitz quadratic form is the integral of $a_t$ against the squared modulus of a trigonometric polynomial, proving that $A_t$ is positive definite even at $t=0$ and $A_t\le MI$. The matrix $B_t$ is the natural $\tau$-algebra counterpart, diagonalized by the discrete sine basis with positive eigenvalues $a_t(j\pi/(n+1))\le M$.

Write $c=\cos\theta$, $h=8+t-4c^2$, $a=h-4c$ and $b=h+4c$. A pair of normalized sine eigenvectors $v_j,v_{n+1-j}$ has opposite restrictions to the even coordinates, whereas the middle sine vector vanishes on those coordinates. Their restrictions for $1\le j\le m$ are an orthogonal basis of the coarse space. Thus $Y$ splits into the middle line and the pairwise lines spanned by $(2-2c)v_j+(2+2c)v_{n+1-j}$. On one such line the quotient above is $$\gamma_\nu(c)=
\frac{(1+c)^2a(1-b/M)^\nu+(1-c)^2b(1-a/M)^\nu}
{(1+c)^2a+(1-c)^2b}.$$ The middle line has eigenvalue $(1-(8+t)/M)^\nu$. This is the sine-algebra formula in the original article.

#### Persistent separation at the source's own pentadiagonal example.

Take $t=0$, so $M=9$. This is exactly Case 3, p. 301 of Fiorentino--Serra [@fiorentino1991]. Set $q=c^2$. For one sweep, $$1-\gamma_1=\frac{a_{\rm eff}}{9},\quad
 a_{\rm eff}=\frac{(h^2-16q)(1+q)}{h(1+q)-8q}.$$ The denominator is positive at all paired finite frequencies, and $$(h^2-16q)(1+q)-8[h(1+q)-8q]=16q(1-q)^2\ge0.$$ Therefore $a_{\rm eff}\ge8$, with equality on the middle frequency. Thus $\rho(L_1(B_0))=1/9$.

For $A_0$, take $y=(1,-1/2,0,\ldots,0)^T$. Since each column of $p$ has coefficient $2$ at its even coordinate and $1$ at each adjacent odd coordinate, $p^Ty=0$. The inverse quadratic-form identity $$y^TA_0^{-1}y=\max_z(2y^Tz-z^TA_0z)$$ allows us to restrict $z$ to its first two coordinates. The principal block is $\left(\begin{smallmatrix}6&-2\\-2&6\end{smallmatrix}\right)$; its inverse yields $y^TA_0^{-1}y\ge11/64$. Since $\|y\|^2=5/4$, $$\rho(L_1(A_0))\ge 1-\frac{5/4}{9\cdot11/64}
 =\frac{19}{99}>\frac19.$$ This disproves asymptotic equality, with a gap independent of $n$.

The original 1991 numerical case also uses two pre-sweeps. For $\nu=2$, direct simplification gives $$\gamma_2=\frac{16q^3-40q^2+25q+2}{81(q+2)}\le \frac7{200}.$$ For a short exact verification, the inequality is equivalent to positivity of $f(q)=734-4433q+8000q^2-3200q^3$. Its degree-three Bernstein coefficient vectors on the three subintervals of length $1/3$ are $$\begin{array}{c|rrrr}
{[0,1/3]}&734&2173/9&1220/27&721/27\\
{[1/3,2/3]}&721/27&74/9&4523/27&10424/27\\
{[2/3,1]}&10424/27&16325/27&7942/9&1101
\end{array}$$ and all are positive. Consequently $$\rho(L_2(A_0))\ge(19/99)^2
 =361/9801>7/200\ge\rho(L_2(B_0)).$$ The discrepancy persists even in the two-pre-sweep scheme. This does not address the separate pre-plus-post smoothing arrangement.

#### A uniformly conditioned variant.

Take $t=1/2$ and $M=19/2$. In the effective eigenvalue calculation, $$(h^2-16q)(1+q)-(17/2)[h(1+q)-8q]
 =2q(1-q)(9-8q)\ge0,$$ giving $\rho(L_1(B_{1/2}))=2/19$ on the middle frequency. The same boundary vector has inverse quadratic form at least $49/306$, from its $2\times2$ principal block. Thus $$\rho(L_1(A_{1/2}))\ge166/931>2/19.$$ Both coefficient matrices now have spectra in $[1/2,19/2]$. Poor conditioning is not the reason for the gap.

#### Empirical spectral distributions are a different matter.

In fact, for fixed smoothing count $\nu$ and the same prolongation, a bounded-rank perturbation of the coefficient matrix preserves the empirical spectral distribution up to $O(1/n)$ in distribution-function distance, without a uniform inverse bound. To see this, let $N$ be a basis matrix of $Y$. The range-restriction eigenvalues of $QS^\nu$ are the generalized eigenvalues of $(N^TA^{-1}S^\nu N,N^TA^{-1}N)$. The number of these eigenvalues below a real threshold $z$ is the negative inertia of the pencil $$N^T A^{-1}(S^\nu-zI)N.$$ If $A$ and $B$ differ by rank $r$, their inverses differ by rank $r$. Their $k$th powers differ by rank at most $kr$. Expanding $$A^{-1}(S^\nu-zI)=(1-z)A^{-1}
 +\sum_{j=1}^\nu\binom{\nu}{j}(-1/M)^j A^{j-1}$$ shows that the pencil differences have rank at most $r(1+\sum_{j=1}^\nu(j-1))$, uniformly in $z$. Inertia changes by at most rank. Adding the same structural zero eigenvalues of the full iterations proves the claimed empirical comparison. The displayed Toeplitz/$\tau$ pairs differ by rank two and have common prolongation. Thus their empirical spectra agree asymptotically even though their spectral radii remain separated.

#### Related work and scope.

The source's exact question is about the iteration's spectral radii, not merely uniform convergence or the asymptotic eigenvalue distribution of the coefficient matrices. Fiorentino--Serra [@fiorentino1991] gave the pentadiagonal numerical example and the sine-algebra formula. Later block- and $\tau$-algebra multigrid work [@fiorentino1996; @serra1996block] investigates convergence factors and uses the spectral analogy; it does not supply the exact boundary separation established here. The cited 1992 Pisa report is not available in full, so 1993 is the earliest verified exact posing. This argument does not contradict convergence with a rate bounded away from one.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the common-kernel inverse Rayleigh formula, used numerical exploration to identify the boundary-supported mechanism, and produced exact symbolic and rational proofs for the original pentadiagonal example, including the two-sweep Bernstein certificate. Numerical estimates are not used in the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Section 9 question, the variational compression, the rational two-sweep bound by exact symbolic expansion, and the rank-inertia comparison.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
