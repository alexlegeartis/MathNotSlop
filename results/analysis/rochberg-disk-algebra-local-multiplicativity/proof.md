## The question

Let $A$ be the disk algebra (supremum norm on the closed unit disk), and $Z(z)=z$. Rochberg (Rochberg 1973, sec. 5) writes $M(F,G)$ for bounded linear maps $T:A\to A$ satisfying $T(F)=G\ne0$ and $T(Ff)=GT(f)$ for all $f\in A$. He conjectures:

> *"If $F$ in $A$ is of norm one and is not an inner function then $M(F,Z)$ is empty."* *[Original question, 1973, p. 353](https://msp.org/pjm/1973/44-1/pjm-v44-n1-p28-p.pdf#page=18)*

::: theorem
**Theorem 1**. *Suppose $F\in A$, $\|F\|_\infty=1$, is noninner, and $G\in A$ is nonconstant inner. If a bounded linear map $T:A\to A$ satisfies $T(Ff)=GT(f)$ for all $f\in A$, then $T=0$.*
:::

## Proof

Let $E=\{\zeta\in\mathbb T:|F(\zeta)|=1\}$, a nonempty proper compact subset of the circle. Iteration and the boundary modulus of $G$ give $$\|Tf\|_\infty=\|G^jTf\|_\infty=\|T(F^jf)\|_\infty
 \le\|T\|\|F^jf\|_\infty .$$ By continuity, $\|F^jf\|_\infty\to\sup_E|f|$: on a neighborhood of $E$ bound $|f|$ by $\sup_E|f|+\epsilon$, and on its compact complement $|F|\le q<1$. Thus $\|Tf\|_\infty\le\|T\|\|f|_E\|_\infty$. The set $E$ has empty planar interior and connected complement. Mergelyan's theorem (Mergelyan 1952) implies density of polynomials in $C(E)$. For integer $k\ge1$, choose polynomials $p_j$ with $F^kp_j\to1$ uniformly on $E$ by approximating $1/F^k$ there. The norm estimate gives $$G^kT(fp_j)=T(F^kfp_j)\longrightarrow T(f).$$ Multiplication by $G^k$ is an isometry, so by completeness $G^kA$ is closed. Hence $T(f)\in G^kA$ for every $k$. The inner function $G$ has an interior zero: otherwise $1/G\in A$ and the maximum principle applied to $G,1/G$ makes it constant. The divisibility forces $T(f)$ to vanish to infinite order there. Thus $T(f)=0$ for every $f$, including $M(F,Z)=\varnothing$.

## Related Work

Rochberg's earlier paper (Rochberg 1971) treats local multiplicativity for unital contractions, and (Rochberg 1973) proves a special case with boundary regularity. McDonald (McDonald 1975, 1977, 1981) studies the restricted norm-one unital class and trace operators, with existence for inner functions and a closed-orbit characterization. These are prior results; the full 1975 and 1977 texts were not accessible for exact comparison. Here neither positivity nor unit norm of the operator is needed, only boundedness and the module relation. The classical Mergelyan theorem is the sole approximation input. Searches of later literature and recent AI-assisted collections found no exact unrestricted intertwiner statement; no absolute priority is asserted.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including isometry iteration, contact-set norm, Mergelyan approximation and infinite-order zero. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-mcd75 .csl-entry}
McDonald, J. N. 1975. "[Convex sets of operators on the disk algebra]{.nocase}." *Duke Mathematical Journal* 42: 787--96.
:::

::: {#ref-mcd77 .csl-entry}
---------. 1977. "[Positive operators on the disk algebra]{.nocase}." *Indiana University Mathematics Journal* 26: 1057--65. <https://doi.org/10.1512/iumj.1977.26.26085>.
:::

::: {#ref-mcd81 .csl-entry}
---------. 1981. "[Closed orbits of convex sets of operators on the disk algebra]{.nocase}." *Pacific Journal of Mathematics* 97: 159--65.
:::

::: {#ref-merg .csl-entry}
Mergelyan, S. N. 1952. "[Uniform approximations of functions of a complex variable]{.nocase}." *Uspekhi Matematicheskikh Nauk* 7 (2): 31--122.
:::

::: {#ref-roch71 .csl-entry}
Rochberg, Richard. 1971. "[Which linear maps of the disk algebra are multiplicative?]{.nocase}" *Pacific Journal of Mathematics* 38: 207--12.
:::

::: {#ref-roch .csl-entry}
---------. 1973. "[Linear maps of the disk algebra]{.nocase}." *Pacific Journal of Mathematics* 44: 337--54. <https://doi.org/10.2140/pjm.1973.44.337>.
:::
:::
