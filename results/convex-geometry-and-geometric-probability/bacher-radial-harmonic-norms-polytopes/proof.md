# Nonisometric polytopes with identical radial harmonic norms (2010)

## The historical question

Bacher (Bacher 2010) asks whether radial harmonic data determine a centered convex set; in particular he asks whether nonisometric polytopes exist

> *"for which the two corresponding sequences of norms coincide?"*
>
> [Original question, 2010](https://mathoverflow.net/questions/24403/a-variation-on-hearing-the-shape-of-a-drum-for-polytopes)

The radial function is the distance from the origin to the boundary on each unit ray. We answer this explicit existence question, not the separate question of all constraints on feasible spectral data.

## Homometric patterns

Put $A=\{0,1,3\}$, $B=\{0,7,12\}$, and $$P=A+B,\qquad Q=A+(12-B).$$ Both sums have distinct terms since the three translated copies of $A$ are disjoint. Their generating polynomials have equal modulus on the unit circle: they are $p_A(z)p_B(z)$ and $z^{12}p_A(z)p_B(z^{-1})$. Here $p_S(z)=\sum_{a\in S}z^a$. For $\eta\in\{0,1\}^k$ let $D_j=P$ or $Q$ according to $\eta_j$, and set $$E_\eta=\left\{\sum_{j=0}^{k-1}32^j t_j:t_j\in D_j\right\},
 \qquad M=15(32^k-1)/31 .$$ All sums are unique by base-32 representation; the sets are distinct, have common size $9^k$, contain $0,M,M-2$, and omit $2$. Their generating polynomials are products of $p_{D_j}(z^{32^j})$, hence have the same modulus on the unit circle. In the cyclic group of order $N_0=2M+1$ the gap from $M$ back to $0$ is uniquely longest. A translation between two such sets must be the identity; a reflection must be $x\mapsto M-x$, which sends $M-2$ to the omitted $2$. Therefore different $E_\eta$ are not dihedrally equivalent. In the group of order $N=2N_0$ define $F_\eta=E_\eta\cup(E_\eta+N_0)$. Dihedral equivalence would descend modulo $N_0$, so it is impossible for different indices.

For every integer $r$, $$\left|\sum_{a\in F_\eta}e^{2\pi ira/N}\right|
 =|1+(-1)^r|\left|p_{E_\eta}(e^{2\pi ir/N})\right|,$$ independent of $\eta$.

## Disjoint truncations

Write $n_j=(\cos(2\pi j/N),\sin(2\pi j/N))$ and $w_j$ for its rotation by $\pi/N$. The circumscribed regular polygon $P_0=\{x:\langle x,n_j\rangle\le1\ \forall j\}$ has vertices $r_*w_j$, $r_*=\sec(\pi/N)$. Set $t=(1+r_*)/2$ and $$P_F=P_0\cap\bigcap_{j\in F}\{x:\langle x,w_j\rangle\le t\}.$$ The $j$-th cut changes the radius only in the open angular wedge between $n_j,n_{j+1}$. The complementary boundary chain has endpoints $n_j,n_{j+1}$, and its other vertices have scalar product with $w_j$ at most $r_*\cos(2\pi/N)<1<t$. Each original facet survives at $n_j$; each new facet is genuine at $tw_j$, which strictly satisfies all other inequalities. Let $K_F=P_F\times[-1/2,1/2]^{d-2}$, omitting the product for $d=2$. For its radial function $\Phi_F$, changing a planar cut affects only the same wedge in the direction of the first two components (the other bounds on the radius are unchanged). Therefore, with $G_j=\Phi_{\{j\}}-\Phi_0$, $$\Phi_F=\Phi_0+\sum_{j\in F}G_j.$$ The nonzero supports of $G_j$ are disjoint. Let $U$ act by pullback of inverse rotation by $2\pi/N$ in the first two coordinates. Then $G_j=U^jG_0$, $U\Phi_0=\Phi_0$. For a bounded Borel function $\Psi$, the same disjoint-support identity holds for $\Psi(\Phi_F)$ with $G_j$ replaced by $\Psi(\Phi_{\{j\}})-\Psi(\Phi_0)$. Integration is independent of $F$ for fixed cardinality, proving equal radial distributions.

## Spectral equality and noncongruence

The orthogonal projection $E_\ell$ to degree-$\ell$ spherical harmonics commutes with rotations. Over $\mathbb C$, its range decomposes orthogonally into eigenspaces of $U$ with eigenvalues $\omega^r$, where $\omega=e^{2\pi i/N}$. In the $r$-th such space the projection of $\Phi_F$ is $$B_{\ell,r}+\left(\sum_{j\in F}\omega^{rj}\right)G_{\ell,r},$$ where $B_{\ell,r},G_{\ell,r}$ are the corresponding projections of $\Phi_0,G_0$; $B_{\ell,r}=0$ for $r\ne0$. By homometry and the common cardinality the squared norm of every component is independent of $\eta$. Summing gives all the claimed harmonic norms. The same proof applies to $\Psi\circ\Phi_F$, and even to degree-wise inner products of two such compositions. The sets $F_\eta$ are antipodally symmetric, so all $K_{F_\eta}$ are centered. Any isometry between them must fix the origin. Facet normals at support distance $1$ are exactly the $n_j$ (new facets have distance $t>1$, cube facets distance $1/2$). Consequently an isometry restricts to a dihedral transformation in their two-dimensional span. It would map the selected normals $w_j$ to each other, contradicting the non-equivalence of $F_\eta$. This establishes the construction in every $d\ge2$.

## Related work

Homometry via polynomial factorization is classical (Rosenblatt and Seymour 1982). The answer to Bacher's post invokes support-function perturbations from (Groemer 1996); the present result is about radial functions of actual polytopes. The related disjoint-patch transfer in (Kravatskiy 2026) uses smooth patches and three-deck data; here finite vertex clipping and cyclic two-deck identities produce arbitrary polytopal spectral fibers. No absolute priority or full spectral characterization is claimed.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including digit uniqueness, the dihedral obstruction, disjoint clipping effects, orthogonal characters and facet distances. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bacher .csl-entry}
Bacher, Roland. 2010. "[A variation on Hearing the shape of a drum for polytopes]{.nocase}." MathOverflow question 24403. <https://mathoverflow.net/questions/24403>.
:::

::: {#ref-groemer .csl-entry}
Groemer, Helmut. 1996. *[Geometric Applications of Fourier Series and Spherical Harmonics]{.nocase}*. Cambridge University Press.
:::

::: {#ref-gp .csl-entry}
Kravatskiy, Alexey. 2026. "[Random triangle shape laws do not determine spherical sets]{.nocase}." <https://mathnotslop.github.io/notes/garcia-pelayo-random-triangle-shape-law/>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-rs .csl-entry}
Rosenblatt, Joseph, and Paul D. Seymour. 1982. "[The structure of homometric sets]{.nocase}." *SIAM Journal on Algebraic and Discrete Methods* 3: 343--50. <https://doi.org/10.1137/0603035>.
:::
:::
