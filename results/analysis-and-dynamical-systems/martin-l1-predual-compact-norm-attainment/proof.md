-2.8ex -0.8ex -.2ex 1.45ex .2exQuestion Martín (Martín 2014) asked whether the compact domain result for isometric $\ell^1$ preduals extends to arbitrary $L^1(\mu)$ preduals. His survey (Martín 2016), Question 3.9, makes the precise question explicit:

> Do all preduals of $L^1(\mu)$ spaces have property $A^k$?

The preceding sentence requires an isometric predual. Property $A^k$ means that for every Banach space $Y$, the norm-attaining compact operators from $X$ to $Y$ are norm dense among all compact operators. -2.8ex -0.8ex -.2ex 1.45ex .2exProof

::: theorem
**Theorem 1**. *Let $X,Y$ be real or complex Banach spaces over the same field, and suppose $X^*=L^1(\mu)$ isometrically. Every compact $T:X\to Y$ is an operator-norm limit of norm-attaining finite-rank operators.*
:::

First consider a finite-rank operator, a finite sum of rank-one terms $u_j\otimes y_j$ with $u_j\in L^1(\mu)$. Simultaneous approximation by integrable simple functions gives, to arbitrary accuracy, an operator $$T_0(x)=\sum_{i=1}^m f_i(x)y_i$$ with positive norm-one $f_i\in L^1(\mu)$ supported on disjoint finite-measure sets $E_i$ (normalize cell indicators and absorb factors into $y_i$). Put $$M=\max_{|z_i|\le1}\left\|\sum_i z_i y_i\right\|.$$ Compactness and convexity ensure a maximizing tuple with all $|z_i|=1$: maximize on the boundary one coordinate at a time. Define $h=\sum_i\overline{z_i}f_i$ (conjugation is trivial in the real case). The Bishop--Phelps theorem (Bishop and Phelps 1961) supplies $h'$ with $\|h'-h\|_1<\delta$ and $x_0\in S_X$ satisfying $h'(x_0)=\|h'\|_1$ after adjusting its phase.

On each finite-measure cell $E_i$, the restriction of $x_0$ as a functional on $L^1(E_i)$ has an $L^\infty$ representative $w_i$ with $|w_i|\le1$. Splitting $h'$ into the disjoint cell restrictions and complement, equality in the norm bound forces equality of the real parts of each evaluation with the respective $L^1$ norm. In particular $w_i h'=|h'|$ almost everywhere on $E_i$. This uses only duality on finite-measure cells.

Let $g_i=z_i f_i h'/|h'|$ on $E_i\cap\{h'\ne0\}$ and zero otherwise. The elementary phase inequality $$|h|\left|\frac{h'}{|h'|}-\frac h{|h|}\right|\le2|h'-h|$$ where both are nonzero gives $\|g_i-f_i\|_1\le 2\delta$, also on zero sets by the triangle inequality. Moreover $g_i(x_0)=z_i\|g_i\|_1$. For $\delta<1/4$, normalize $G_i=g_i/\|g_i\|_1$. Then $\|G_i-f_i\|_1\le4\delta$ and $G_i(x_0)=z_i$. The finite-rank map $S(x)=\sum_i G_i(x)y_i$ satisfies $$\|S-T_0\|\le4\delta\sum_i\|y_i\|,\qquad
\|S\|\le M=\|S(x_0)\|.$$ It is norm-attaining and approximates $T_0$ arbitrarily closely.

Finally $L^1(\mu)$ has the approximation property (finite-measure simple-function averaging projections approximate any finite set and, by uniform boundedness, compact sets). For compact $T$, approximate its compact adjoint $T^*$ by $LT^*$ with a finite-rank $L:X^*\to X^*$. Write $Lf=\sum_j F_j(f)u_j$ with $F_j\in X^{**}$ and $u_j\in X^*$. Since $T$ is compact, $T^{**}$ takes values in canonical $Y$, by weak-star density and compactness. Thus $LT^*$ is the adjoint of the finite-rank operator $T_1(x)=\sum_j u_j(x)T^{**}F_j$; its error in norm equals the adjoint error. Apply the finite-rank argument to $T_1$. This proves the theorem. -2.8ex -0.8ex -.2ex 1.45ex .2exRelated work The source already proves the $\ell^1$ predual case; $L^1$ as a domain and $C_0(L)$ as a domain are also classical examples. The range-space counterpart $B^k$ for $L^1$ preduals is known and is a different assertion. Kadets et al. (Kadets et al. 2020) provide finite-dimensional subspace criteria and the $\ell^1$ predual example. The present proof uses a single norm-attaining functional and disjoint phase alignment rather than a general property-$A$ statement. It does not address merely isomorphic preduals, the full operator property $A$, or the separate $c_0$ question. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI Dot developed the disjoint phase-alignment proof and checked the precise historical question and related literature. No absolute priority or proof-assistant verification is claimed. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers A separate OpenAI Dot reviewer independently checked the real and complex phase argument, finite-measure cell duality and compact-to-finite-rank reduction.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bp .csl-entry}
Bishop, Errett, and Robert R. Phelps. 1961. "A Proof That Every Banach Space Is Subreflexive." *Bulletin of the American Mathematical Society* 67: 97--98.
:::

::: {#ref-klmw .csl-entry}
Kadets, Vladimir, Ginés López, Miguel Martín, and Dirk Werner. 2020. "Norm Attaining Operators of Finite Rank." In *The Mathematical Legacy of Victor Lomonosov: Operator Theory*, 157--88. De Gruyter. <https://doi.org/10.1515/9783110656756-013>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-martin14 .csl-entry}
Martín, Miguel. 2014. "Norm-Attaining Compact Operators." *Journal of Functional Analysis* 267 (5): 1585--92. <https://doi.org/10.1016/j.jfa.2014.05.019>.
:::

::: {#ref-martin15 .csl-entry}
---------. 2016. "The Version for Compact Operators of Lindenstrauss Properties a and b." *Revista de La Real Academia de Ciencias Exactas, Físicas y Naturales. Serie A. Matemáticas* 110: 269--84. <https://doi.org/10.1007/s13398-015-0219-5>.
:::
:::
