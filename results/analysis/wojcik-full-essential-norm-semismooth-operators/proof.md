::: slopquestion
Which operators between Hilbert spaces are semi-smooth when their distance to the compact operators equals their norm?
:::

For bounded operators $A,B:H\to E$, with Hilbert domain $H$ and Banach target $E$, use the author's norm derivative convention $$\rho'_\pm(A,B)=\|A\|\lim_{t\to0^\pm}\frac{\|A+tB\|-\|A\|}{t},\qquad
\rho'=\tfrac12(\rho'_++\rho'_-).$$ Semi-smoothness means additivity of $B\mapsto\rho'(A,B)$, with real perturbations $t$. This is not the Newton-method notion of semismoothness.

::: theorem
**Theorem 1**. *If $A\ne0$ and $\operatorname{dist}(A,\mathcal K(H,E))=\|A\|$, then $A$ is not semi-smooth. The zero operator is semi-smooth.*
:::

::: proof
*Proof.* Put $a=\|A\|>0$. For any finite-dimensional subspace $M$ with orthogonal projector $P_M$, $AP_M$ is compact. Thus $$a\le\|A-AP_M\|=\|A|_{M^\perp}\|\le a.$$ Choose an orthonormal sequence $x_n$ with $\|Ax_n\|>a-1/n$ recursively in the successive orthogonal complements. Partition it into three infinite subsequences, and let $P_1,P_2,P_3$ be projections onto their closed spans. They are mutually orthogonal and $\|AP_j\|=a$ for each $j$. No orthogonality of the images is required. Set $B=A(P_1-P_2)$ and $C=A(P_3-P_2)$. For $|t|<1/2$, $$\|A+tB\|=\|A+tC\|=a(1+|t|).$$ The upper bound is the product of the norm of $A$ and the norm of the diagonal factor; the matching lower bound follows along the norming subsequence with the largest factor. Therefore $\rho'(A,B)=\rho'(A,C)=0$. Likewise $$\|A+t(B+C)\|=
\begin{cases}
a(1+t),&t\ge0,\\
a(1-2t),&t\le0.
\end{cases}$$ Hence $\rho'(A,B+C)=-a^2/2$, contrary to additivity. At $A=0$ the prefactor makes both derivatives zero. ◻
:::

For real Hilbert spaces of dimensions at least two, Theorem 2 of [@woj] already shows that under the strict gap $\operatorname{dist}(A,\mathcal K)<\|A\|$, semi-smoothness holds exactly when the span of the unit norm-attaining vectors has dimension at most two. The present theorem supplies the complementary case: the classification consists of zero and precisely those strict-gap operators. The strict-gap theorem itself is not a new claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the orthogonal norming-subspace argument, extending the finite-dimensional obstruction in the original article. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source definition, compact-distance equality, projection norm equalities and derivative signs.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
