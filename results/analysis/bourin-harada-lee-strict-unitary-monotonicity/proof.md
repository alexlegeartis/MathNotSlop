# Failure of unitary domination under smooth increasing functional calculus (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

Strict order between bounded self-adjoint operators need not be preserved by a smooth strictly increasing function, even up to unitary equivalence of the larger operator. We construct positive trace-class operators $A,B$ with $B-A$ positive and injective, and a $C^\infty$ strictly increasing function $h$ for which $h(A)\not\leq Uh(B)U^*$ for every unitary $U$. The construction uses interlacing eigenvalues and a codimension-one compression identity for Fredholm determinants. A scalar translation also yields boundedly invertible inputs. This gives a negative answer to Conjecture 2.11 of Bourin, Harada and Lee.

## Original question
For a separable Hilbert space $H$, Bourin, Harada and Lee [Bourin, Harada and Lee, 2014, p. 27](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/subadditivity_inequalities_for_compact_operators.pdf) write $A\leq_a B$ if $B-A$ is positive and injective, equivalently if $\langle(B-A)v,v\rangle>0$ for every nonzero $v\in H$. Strict order here does not require the difference to be bounded below by a positive multiple of the identity.

Their Conjecture 2.11, posed in the article published electronically on 30 May 2012 (in print in 2014), has the following formulation [Bourin, Harada and Lee, 2014, p. 30](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/subadditivity_inequalities_for_compact_operators.pdf).
Let $h(t)$ be a continuous, (strictly) increasing function on the real line and let $A,B\in\mathbb B$ be Hermitian and such that $A\leq_a B$. Then, for some unitary $U\in\mathbb B$, we have
$$
 h(A)\leq_a Uh(B)U^*.
$$
The conjecture does not require either input separately to be injective. Just before posing it, the authors establish the comparison for two positive injective compact operators under strict order by matching eigenvalues and eigenbases. Our counterexample does not contradict that special case.

## A counterexample

**Theorem.** There exist positive trace-class operators $A,B$ on $\ell^2(\mathbb N)$ with $A\leq_a B$, and a globally $C^\infty$ strictly increasing function $h:\mathbb R\to\mathbb R$ with $h(0)=0$, such that $h(A)$ and $h(B)$ are positive trace-class operators and
$$
 h(A)\not\leq Uh(B)U^*
 \quad\text{for every unitary }U.
$$
Here the failed comparison is the ordinary (nonstrict) Löwner order. The inputs can instead be chosen boundedly invertible, retaining the same failure for a translated strictly increasing function.

### Strict order and interlacing
Let $(v_j)_{j\geq1}$ be the standard orthonormal basis, put $b_j=2^{-j}$ and define $Bv_j=b_jv_j$. Choose
$$
 y=c\sum_{j\geq1}b_jv_j,\qquad
 \|y\|=1,\qquad x=B^{-1/2}y,\qquad w=B^{1/2}y.
$$
The vector $x$ exists in $\ell^2$ since $\sum_j b_j<\infty$. Moreover $\langle x,w\rangle=1$. Write $ww^*$ for the rank-one operator $z\mapsto\langle z,w\rangle w$ (inner products are linear in the first variable). Then
$$
 A_0=B-ww^*=B^{1/2}(I-yy^*)B^{1/2}\geq0,
 \qquad \ker A_0=\operatorname{span}\{x\}.
$$
Indeed, $A_0z=0$ is equivalent to $B^{1/2}z$ belonging to the span of $y$, and $B^{1/2}$ is injective.

We use the standard rank-one secular equation to describe the positive spectrum. If $\lambda>0$ differs from every $b_j$, then $\lambda$ is an eigenvalue of $A_0$ exactly when
$$
 F(\lambda)=1-\sum_{i\geq1}\frac{|\langle w,v_i\rangle|^2}{b_i-\lambda}=0.
$$
This follows by solving $(B-\lambda I)z=\langle z,w\rangle w$. The operator $B-\lambda I$ is invertible, so a nonzero solution is a scalar multiple of $(B-\lambda I)^{-1}w$. For $\lambda\in(b_{j+1},b_j)$ the series and its derivative converge uniformly on compact subintervals, and
$$
 F'(\lambda)=-\sum_{i\geq1}\frac{|\langle w,v_i\rangle|^2}{(b_i-\lambda)^2}<0.
$$
As $\lambda$ approaches $b_{j+1}$ from above or $b_j$ from below, $F$ tends to $+\infty$ or $-\infty$, respectively, because all coordinates of $w$ are nonzero. There is one simple eigenvalue $c_j$ in each interval $(b_{j+1},b_j)$. No $b_j$ is an eigenvalue: the $j$th coordinate of $(B-b_jI)z=\langle z,w\rangle w$ forces $\langle z,w\rangle=0$, so $z$ is a multiple of $v_j$ and hence zero. Since $A_0\leq B$, there is no eigenvalue above $b_1$. By compactness, these exhaust the positive spectrum.

Let $(u_j)_{j\geq1}$ be orthonormal eigenvectors for the $c_j$, and let $e=x/\|x\|$. Together they form an orthonormal basis. We now lower each positive eigenvalue of $A_0$:
$$
 a_j=\frac{c_j+b_{j+1}}2,\qquad
 A=\sum_{j\geq1}a_j u_j u_j^*,\qquad Ae=0.
$$
The strict interlacing
$$
 b_{j+1}<a_j<c_j<b_j
$$
is preserved. Both $A$ and $B$ are positive trace-class operators. Also
$$
 B-A=ww^*+\sum_{j\geq1}(c_j-a_j)u_j u_j^* .
$$
A vector at which this positive operator has zero quadratic form must be orthogonal to every $u_j$ and to $w$. It must therefore be a multiple of $x$ orthogonal to $w$, which is zero. This proves $A\leq_a B$ even though $\ker A$ is one-dimensional and $\ker B=\{0\}$.

### A smooth increasing change of spectrum
Put $\delta_j=2^{-j-2}$. Choose a smooth strictly increasing step function $\eta:[0,1]\to[0,1]$ with endpoints 0 and 1 and with all positive-order derivatives zero at both endpoints. For example, normalize the integral of $\exp(-1/(s(1-s)))$ on $0<s<1$, extended by zero at the endpoints. Let
$$
 \ell_j=\min\{1,a_j-b_{j+1},b_j-a_j\},\qquad
 C_j=\max\{1,\|\eta^{(k)}\|_\infty:1\leq k\leq j\}.
$$
Inductively choose positive $t_j$ with
$$
 t_j\leq \frac{2^{-j}\ell_j^j}{C_j},
 \qquad t_{j+1}<t_j/4 .
$$
Set $h(0)=0$ and prescribe
$$
 h(b_j)=t_j,\qquad h(a_j)=(1-\delta_j)t_j.
$$
These values are strictly ordered along the ordered set of nodes. On each interval between consecutive positive nodes, interpolate from its left value $L$ to its right value $R$ by
$$
 L+(R-L)\eta\left(\frac{s-\alpha}{\beta-\alpha}\right),
 \qquad \alpha\leq s\leq\beta,
$$
where $\alpha,\beta$ are the endpoints of that interval. The result is smooth across every positive node.

For a fixed $k\geq1$ and $j\geq k$, the $k$th derivative on both subintervals of $[b_{j+1},b_j]$ has magnitude at most $t_j C_j\ell_j^{-k}\leq2^{-j}$. Thus $h$ and all its positive-order derivatives tend to zero from the right at zero. Successive applications of the mean-value theorem show that the extension at zero is smooth with every derivative zero there. Extend to negative arguments by $h(s)=-\exp(1/s)$ for $s<0$, and above $b_1$ by $h(s)=t_1+\exp(-1/(s-b_1))$. Both extensions are strictly increasing and smooth at their attachment points. The resulting $h$ is globally smooth and strictly increasing.

Let $E=h(A)$ and $D_0=h(B)$. Their positive eigenvalues, in decreasing order, are
$$
 \lambda_j(E)=(1-\delta_j)t_j,\qquad
 \lambda_j(D_0)=t_j.
$$
Both sequences are summable; $\ker E=\operatorname{span}\{e\}$ and $D_0$ is injective. Their relative eigenvalue losses are summable, since
$$
 \prod_{j\geq1}\frac{\lambda_j(E)}{\lambda_j(D_0)}
 =\prod_{j\geq1}(1-\delta_j)>0.
$$
The next step shows that this is incompatible with ordinary unitary domination.

### The compression determinant obstruction
For a positive trace-class operator $T$ and $r>0$, write
$$
 \Delta_r(T)=\det(I+rT)=\prod_{j\geq1}(1+r\lambda_j(T)),
$$
using its positive eigenvalues with multiplicity (zeros contribute factors 1). The product is finite and positive because $\sum_j\lambda_j(T)<\infty$. The min-max principle implies that $0\leq S\leq T$ entails $\Delta_r(S)\leq\Delta_r(T)$.

Let $D$ be a positive trace-class operator, $e$ a unit vector and $P=I-ee^*$. The codimension-one compression identity
$$
 \frac{\Delta_r(PDP)}{\Delta_r(D)}
 =\langle(I+rD)^{-1}e,e\rangle
$$
is the trace-class form of the spectral product identity of Gérard and Grellier [Gérard and Grellier, 2012, Proposition 1](https://arxiv.org/pdf/1011.5479v1#page=11); [Gérard and Grellier, 2014, Proposition 1](https://arxiv.org/pdf/1201.4971v1#page=8); see also Bownik and Jasper [Bownik and Jasper, 2026, Lemmas 4.1–4.2 and equation (4.3)](https://arxiv.org/pdf/2612.05837v1#page=16), who give the result for general compact positive operators and relate it to Simon's rank-one perturbation formula [Simon, 1995, Theorem I.13](https://doi.org/10.1090/crmp/008/04). We include a direct proof in the trace-class case.

Let $D_N$ be the restriction of $D$ to the span of its first $N$ positive eigenvectors, or all if fewer exist, extended by zero on the orthogonal complement. On the finite-dimensional span of these eigenvectors and $e$, the Schur-complement formula for $I+rD_N$ in the decomposition $\mathbb Ce\oplus e^\perp$ gives
$$
 \frac{\Delta_r(PD_NP)}{\Delta_r(D_N)}
 =\langle(I+rD_N)^{-1}e,e\rangle;
$$
the other directions contribute only identity factors. Now $D_N\uparrow D$ and $PD_NP\uparrow PDP$ and both converge in operator norm. By the min-max principle their ordered eigenvalues increase to those of the respective limits. Monotone convergence applied to $\log(1+r\lambda_j)$ gives convergence of both determinants. The right-hand side converges by norm convergence of the resolvents. This proves the identity.

Suppose that some unitary $U$ satisfies $E\leq D=UD_0U^*$. Since $E=PEP$, compression gives $E\leq PDP$. Consequently
$$
 \frac{\Delta_r(E)}{\Delta_r(D)}
 \leq\langle(I+rD)^{-1}e,e\rangle
 \longrightarrow0\qquad (r\to\infty),
$$
where the limit follows from the spectral theorem and dominated convergence, using $\ker D=\{0\}$.

On the other hand, the spectra specified above give
$$
 \frac{\Delta_r(E)}{\Delta_r(D)}
 =\prod_{j\geq1}\frac{1+r(1-\delta_j)t_j}{1+rt_j}
 \geq\prod_{j\geq1}(1-\delta_j)>0
 \qquad(r>0).
$$
The lower bound is independent of $r$, a contradiction. This proves that even ordinary unitary domination fails.

### Invertible inputs and approximate order
Set $\widetilde A=I+A$, $\widetilde B=I+B$, and $\widetilde h(s)=2+h(s-1)$. Both input operators are bounded below by $I$, and $\widetilde B-\widetilde A=B-A$ remains positive injective. Functional calculus gives $\widetilde h(\widetilde A)=2I+E$ and $\widetilde h(\widetilde B)=2I+D_0$, so the claimed unitary comparison would imply the already impossible $E\leq UD_0U^*$. The difference of the inputs is compact and thus not bounded below by a positive multiple of $I$, as is permitted by the original conjecture.

In the unshifted example, for every $\varepsilon>0$ there is nevertheless a unitary $U_\varepsilon$ such that $E\leq U_\varepsilon D_0U_\varepsilon^*+\varepsilon I$. Indeed, align the first $N$ positive eigenvectors of the two operators, where $E$ has smaller eigenvalues, and extend the finite alignment arbitrarily to a unitary on the infinite-dimensional orthogonal complements. On the complementary space the norm of $E$ tends to zero with $N$, while $U_\varepsilon D_0U_\varepsilon^*$ is positive. Thus the obstruction concerns exact domination, not its approximation.

## Related Work
The rank-one eigenvalue equation, interlacing and compression determinant formula are established tools. In particular, Gérard and Grellier derived the spectral product for Hankel operators [Gérard and Grellier, 2012, Proposition 1, equation (19)](https://arxiv.org/pdf/1011.5479v1#page=11) and extended it to compact rank-one perturbations [Gérard and Grellier, 2014, Section 2.2, Proposition 1, equation (13)](https://arxiv.org/pdf/1201.4971v1#page=8). Bownik and Jasper [Bownik and Jasper, 2026, Section 4](https://arxiv.org/pdf/2612.05837v1#page=16) use the exact codimension-one compression identity in their work on diagonals of compact operators; the passage from a compression to a rank-one perturbation is explicitly given there. Kernel-sensitive majorization in the infinite-dimensional Schur–Horn problem is also studied by Loreaux and Weiss [Loreaux and Weiss, 2015](https://doi.org/10.1016/j.jfa.2014.10.020). These diagonal problems are distinct from the unitary-order functional-calculus question.

Our argument uses these tools to construct strict input order and then changes the spectra by a smooth increasing function so that their relative eigenvalue losses become summable. The compression identity then obstructs domination of the transformed operator with a nontrivial kernel. No novelty is claimed for the identity or the rank-one spectral analysis itself. The scalar translation shows that the failure is not restricted to inputs with zero eigenvalues. The conclusion answers Conjecture 2.11 alone; it does not concern the preceding positive injective compact special case or Conjectures 2.10 and 3.3 of Bourin, Harada and Lee.

## AI Usage
OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot researcher verified the proof, original question and related literature within the stated scope. No formalization or human review is claimed.
