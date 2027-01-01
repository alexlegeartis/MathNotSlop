# The sharp power threshold in Hardy's inequalities (2008)

Alexey Kravatskiy  
Research led by OpenAI Dot  
Note 1202. First published 24 December 2026; revised 1 January 2027.

**Abstract.** We prove, directly using dyadic kernels, that the sharp power threshold is $\alpha=1$ in the analytic $H^1$ Hardy inequalities on the circle and the line, answering the final question of Sababheh (2008). On each space one function makes the weighted Fourier-power expression infinite for every $0<\alpha<1$. The circle obstruction already follows from Pavlović's 2013 characterization of decreasing coefficients, and localization gives the line obstruction. Our direct construction also yields a formal proof relative to the classical order-one inequalities and Fourier inversion.

On the circle $\mathbb T=[0,2\pi)$ use the normalized measure $dt/(2\pi)$, Fourier coefficients $\widehat f(n)=(2\pi)^{-1}\int_0^{2\pi}f(t)e^{-int}\,dt$ and the analytic space $H^1(\mathbb T)$ of integrable functions with all negative Fourier coefficients zero. On the line we use $\widehat g(\xi)=\int_{\mathbb R}g(x)e^{-ix\xi}\,dx$ and the analytic space $H^1(\mathbb R)$ of integrable functions whose Fourier transform vanishes for $\xi<0$.

Sababheh [2, Eq. (1.1) and Remark 1, pp. 1,5–6] recalls the classical order-one circle inequality and deduces the estimates at orders $\alpha\ge1$; his Theorem 2.3 gives the line estimate for $\alpha\ge2$ under the extra integrability of the primitive. At the end he asks:
> For which $\alpha>0$ do the Hardy inequalities with Fourier powers $\alpha$ hold on $H^1(\mathbb T)$ and $H^1(\mathbb R)$, and what is the least such $\alpha$?
> [Sababheh, Remark 1, p. 6 (2008), paraphrased](https://emis.de/ft/14175#page=6).

The classical order-one bound on the whole analytic line is proved in his subsequent work [3, Theorem 3.1, pp. 3–4]; see also [4, Corollary 3.2, pp. 168–169]. The remaining obstruction below one follows from Pavlović [1, Theorem 1.1] and standard localization, as explained after the proof. We give an alternative construction using analytic kernels concentrated on disjoint dyadic blocks. We do not treat the distinct two-sided inequalities for arbitrary $L^1$ functions.

**Theorem.** For a positive exponent $\alpha$, there is a finite constant $C_\alpha$ such that
\[
\sum_{n\ge1}\frac{|\widehat f(n)|^\alpha}{n}\le C_\alpha\|f\|_1^\alpha
\qquad(f\in H^1(\mathbb T))
\]
if and only if $\alpha\ge1$. The same statement holds on the line for
\[
\int_0^\infty\frac{|\widehat g(\xi)|^\alpha}{\xi}\,d\xi
\le C_\alpha\|g\|_1^\alpha
\qquad(g\in H^1(\mathbb R)).
\]
Moreover, one function on each space makes the corresponding weighted sum or integral infinite simultaneously for every $0<\alpha<1$.

**Proof.** For $\alpha\ge1$, write $f$ for a function in either space. A function of zero $L^1$ norm has identically zero Fourier data and satisfies the estimate. For positive norm, the bound $|\widehat f|\le\|f\|_1$ implies
\[
|\widehat f|^\alpha\le \|f\|_1^{\alpha-1}|\widehat f|.
\]
At a zero Fourier value both sides vanish; otherwise this follows by monotonicity of the nonnegative power $\alpha-1$. Inserting the estimate in the classical order-one Hardy inequality gives the desired bound, with the same constant for every $\alpha\ge1$.

For the converse, first choose a positive summable sequence $(c_j)_{j\ge0}$ with
\[
\sum_{j\ge0}c_j^\alpha=\infty\qquad(0<\alpha<1).
\]
To obtain the same divergent sequence of powers for every subunit exponent, use the following family of normalized rows. For $r\ge0$ put $p_r=1+1/(r+1)$ and $M_r=\sum_{m\ge0}(m+1)^{-p_r}$. By the $p$-series criterion each $M_r$ is positive and finite. Reindex the double sequence
\[
u_{r,m}=\frac{2^{-r}}{M_r}(m+1)^{-p_r}
\]
by a bijection from $\mathbb N$ to $\mathbb N^2$. Its sum is $\sum_r2^{-r}=2$. For any $0<\alpha<1$ choose $r$ with $\alpha p_r<1$. The $r$th row alone has divergent sum of its $\alpha$th powers. This gives the required single sequence.

Set $N_j=2^j$. Each frequency block $[N_j,2N_j)$ has total reciprocal weight bounded below independently of $j$, whether we sum over integers or integrate on the real line. We construct analytic kernels with uniform $L^1$ norm and nonnegative Fourier data bounded below on their respective blocks.

On the circle use the finite polynomial
\[
D_M(t)=\sum_{k=0}^{M-1}e^{ikt},\qquad F_j(t)=\frac{D_{2N_j}(t)^2}{2N_j}.
\]
All frequencies are nonnegative. By normalized exponential orthogonality the integral of $|D_M|^2$ is $M$, so $\|F_j\|_1=1$. Expanding the square, the Fourier coefficient at a nonnegative integer $n$ equals the number of ordered pairs $0\le k,l<M$ with $k+l=n$, divided by $M$, and is zero for negative $n$. In particular for $0\le n<M$ it is $(n+1)/M$. Hence
\[
\widehat F_j(n)\ge\tfrac12\qquad(N_j\le n<2N_j).
\]

On the line choose $a_j=N_j^{-1}$ and
\[
G_j(x)=\frac{a_j}{(a_j-ix)^2}.
\]
Indeed $|G_j(x)|=a_j/(a_j^2+x^2)$; substitution $x=a_j u$ and integration of $(1+u^2)^{-1}$ give $\|G_j\|_1=\pi$. For clarity we verify the Fourier formula. For $a>0$, set
\[
\phi_a(t)=\begin{cases}2\pi a t e^{-at}&t>0,\\0&t\le0.\end{cases}
\]
We claim that the Fourier transform of $\phi_a$ at $y$ is $2\pi G_a(-y)$, where $G_a(x)=a/(a-ix)^2$. If $\Re z<0$, the integral $\int_0^\infty t e^{zt}\,dt$ is absolutely convergent and equals $1/z^2$. To see this, integrate the derivative of $(zt-1)e^{zt}/z^2$; the limit at infinity is zero because $t e^{(\Re z)t}\to0$. Absolute integrability follows from $t e^{-2bt}\le b^{-1}e^{-bt}$ for $b=-\Re z/2>0$, using $bt\le e^{bt}$. Taking $z=-a-iy$ and multiplying by $2\pi a$ gives the claim. Both $\phi_a$ and this transform are integrable. The classical Fourier inversion formula [3, §2, p. 2] then yields $\widehat G_a=\phi_a$ almost everywhere after changing the integration variable $y\mapsto-y$. Equality holds everywhere: $\phi_a$ is continuous at zero as well as elsewhere, and the Fourier transform of an integrable function is continuous by dominated convergence. Two continuous functions equal almost everywhere on the line are equal everywhere. Thus
\[
\widehat G_j(\xi)=2\pi a_j\xi e^{-a_j\xi}\mathbf1_{\{\xi>0\}}.
\]
This is nonnegative, vanishes on the negative semiaxis, and on $[N_j,2N_j)$ is at least $2\pi e^{-2}$ since $1\le a_j\xi<2$.

Now set $f=\sum_j c_j F_j$ and $g=\sum_j c_j G_j$. The series of $L^1$ norms converge. Tonelli's theorem gives an integrable sum of absolute values, so both series converge absolutely almost everywhere and in $L^1$. Dominated convergence with the modulus-one Fourier factor gives the corresponding sums for the Fourier values. In particular $f\in H^1(\mathbb T)$ and $g\in H^1(\mathbb R)$; every negative-frequency value is a sum of zeros. The Fourier values of the summands are all nonnegative, so there is no cancellation between the kernels. On the $j$th dyadic block their magnitudes satisfy
\[
|\widehat f(n)|\ge c_j/2,\qquad
|\widehat g(\xi)|\ge 2\pi e^{-2}c_j .
\]

For each $0<\alpha<1$, the first block contains $N_j$ integers, each with reciprocal at least $1/(2N_j)$. Its contribution to the circle sum is therefore at least $\frac12(1/2)^\alpha c_j^\alpha$. On the line the block has length $N_j$ and $1/\xi\ge1/(2N_j)$; its contribution is at least $\frac12(2\pi e^{-2})^\alpha c_j^\alpha$. In both cases the blocks are disjoint, and the sum of these lower bounds is infinite. The functions do not depend on $\alpha$. This proves necessity and the simultaneous divergence assertions, and hence the exact thresholds.

□

## Related work and scope

Pavlović [1, Theorem 1.1, p. 624] shows that an analytic function with decreasing nonnegative coefficients $a_n\downarrow0$ belongs to $H^1$ exactly when $\sum_{n\ge0}a_n/(n+1)<\infty$. Take
\[
a_n=\frac{1}{\log(n+e^e)\bigl(\log\log(n+e^e)\bigr)^2}.
\]
The condition holds by the integral test. For each $0<\alpha<1$, however, $\sum_{n\ge1}a_n^\alpha/n$ diverges, by the substitution $t=\log x$ in the integral test (the tail is comparable to $t^{-\alpha}(\log t)^{-2\alpha}$). This gives the entire circle obstruction with the same coefficient sequence for every such $\alpha$. In fact, the summation-by-parts proof of Pavlović's theorem gives the integrable boundary function directly as the $L^1$-convergent sum $\sum_{k\ge0}(a_k-a_{k+1})D_{k+1}$: the Dirichlet norm bound $O(\log(k+2))$ and the convergent weighted sum ensure absolute convergence in $L^1$.

The line obstruction follows by localization. Choose a smooth nonnegative function $\psi$ compactly supported in $(0,1/2)$ and bounded below by a positive constant on a nondegenerate closed interval $I$ in that support. Write $h$ for its inverse Fourier transform, a Schwartz function, and extend the boundary function $F$ with coefficients $a_n$ periodically to $\mathbb R$. Multiplication by $h$ sends periodic $L^1$ continuously into $L^1(\mathbb R)$: the sum of the suprema of $|h|$ over all intervals $[2\pi k,2\pi(k+1)]$, $k\in\mathbb Z$, is finite. Thus the approximating polynomials above give $G=hF\in L^1(\mathbb R)$, and their transforms converge uniformly, with
\[
\widehat G(\xi)=\sum_{n\ge0}a_n\psi(\xi-n).
\]
The bump supports are disjoint, vanish on negative frequencies and give a positive lower bound times $a_n$ on each translate $n+I$. Hence the integral at order $\alpha$ is bounded below by a positive constant times $\sum_{n\ge1}a_n^\alpha/(n+1)=\infty$ for every $0<\alpha<1$. This line argument is a consequence of the earlier circle theorem, not a result stated by Pavlović. Our proof above instead builds the line witness directly and shares the same summable weights and dyadic scales with the circle witness.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3f428ab8ecbf3ec88532c5ca2384ce81560e6a04/results/analysis/sababheh-hardy-power-threshold/lean) verifies the exact two thresholds and simultaneous witnesses in the actual integrable-function models, including normalized circle measure, every negative-frequency constraint, the kernel norms and Fourier formulas, the summable mixtures, and the disjoint-block lower bounds. The extended-real sums and integrals represent divergence by $+\infty$.

It uses three established inputs explicitly: the order-one circle inequality [2, Eq. (1.1), p. 1] and the order-one line inequality [3, Theorem 3.1], used only for sufficiency, and Fourier inversion [3, §2] for an integrable function with integrable transform. The inversion hypothesis is only applied to the continuous $\phi_a$, after both integrability conditions have been checked. The circle witness requires none of these inputs; the line witness requires only inversion. Mathlib already provides [Fourier inversion for continuous integrable functions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/Inversion.lean#L174) in its $2\pi$-frequency convention, and [orthonormality of circle monomials](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/AddCircle.lean#L272); these ingredients are not imported here. All 14 modules were independently replayed successfully; the 12 reported declarations use only standard Lean axioms. The localization argument in Related work is not part of this formalization.

## AI Usage

OpenAI Dot developed the dyadic witnesses, simplified the construction and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior work and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/0190ceacdf270f5ebed5a6476ead5f627de8dfd2/results/analysis/sababheh-hardy-power-threshold/note.pdf) used logarithmic weights and rational circle kernels. We replace these with normalized $p$-series rows and finite Dirichlet squares, retain the line kernel, and supply formal verification of the resulting direct proof. The threshold and simultaneous-divergence conclusions are unchanged. We have also corrected the order-one line reference and included the earlier implication of Pavlović's theorem.

## References

1. Miroslav Pavlović. *Analytic functions with decreasing coefficients and Hardy and Bloch spaces*. Proceedings of the Edinburgh Mathematical Society, 56(2):623–635, 2013. [doi:10.1017/S001309151200003X](https://doi.org/10.1017/S001309151200003X)
2. Mohammad Sababheh. [*Hardy-type inequalities on the real line*](https://emis.de/ft/14175). Journal of Inequalities in Pure and Applied Mathematics, 9(3):Article 72, 2008.
3. Mohammad Sababheh. [*A study of the real Hardy inequality*](https://ftp.gwdg.de/pub/EMIS/journals/JIPAM/images/307_08_JIPAM/307_08.pdf). Journal of Inequalities in Pure and Applied Mathematics, 10(4):Article 104, 2009.
4. Mohammad Sababheh. *Hardy inequalities on the real line*. Canadian Mathematical Bulletin, 54(1):159–171, 2011. [doi:10.4153/CMB-2010-091-8](https://doi.org/10.4153/CMB-2010-091-8)
