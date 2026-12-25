## The question

Van der Jagt, Jongbloed and Vittorietti (Jagt, Jongbloed, and Vittorietti 2023, Concluding remarks) establish the result for strictly convex bodies and polytopes but ask:

> *"Whether these distribution functions are absolutely continuous for all convex bodies remains an open problem."* *[Original question, 2023, p. 182](https://www.ias-iss.org/ojs/IAS/article/download/2923/1186#page=12)*

::: theorem
**Theorem 1**. *Let $K\subset\mathbb R^d$ be a compact convex body with interior, $d\ge2$, and $1\le k<d$. The $k$-volume of its intersection with an isotropic uniformly random affine $k$-plane conditioned to hit $K$ has an absolutely continuous distribution. This holds for any law absolutely continuous with respect to invariant affine-plane measure on hitting planes.*
:::

## Hyperplane sections

For $u\in S^{d-1}$ put $a(u)=\min_K u\cdot x$, $b(u)=\max_K u\cdot x$, $H(u,t)=\{x:u\cdot x=t\}$ and $f(u,t)=\operatorname{vol}_{d-1}(K\cap H(u,t))$. The invariant measure is proportional to $d\sigma(u)\,dt$; reversing $(u,t)$ gives harmless duplication. Except for the offset-null endpoints the section is full-dimensional. The domain $D=\{(u,t):a(u)<t<b(u)\}$ is open and $f$ is Borel, by integrating the indicator of $K$ against hyperplane coordinates in continuous local orthonormal frames.

By Brunn--Minkowski (Schneider 2014), for fixed $u$, the function $f(u,t)^{1/(d-1)}$ is positive and concave on $(a(u),b(u))$. Outside its maximum plateau it is strictly monotone on the increasing and decreasing branches. The inverse on each branch is locally Lipschitz: on a compact subinterval of the increasing branch, compare secant slopes to a fixed point further right with strictly higher value; the decreasing branch is analogous. By countable compact exhaustion the offset-preimage of a null set is null off the plateau interior. Taking a positive $(d-1)$st root preserves null sets locally away from zero. This is the monotonicity step of the original work.

## Equal-volume plateaux are prisms

Suppose $(u,t)\in D$ is in the interior of a maximum plateau. Choose $a(u)<r<t<s<b(u)$ in the plateau and set $C=K\cap H(u,r)$, $C'=K\cap H(u,s)$, $M=f(u,t)>0$. Convexity includes $(1-\lambda)C+\lambda C'$ in the intermediate section of volume $M$. Equality in Brunn--Minkowski for the parallel-identified sections forces equal-volume homothetic bodies, hence translates (for dimension one, equal interval lengths suffice). Write $C'=C+(s-r)v$, $u\cdot v=1$. Inclusion of full-dimensional compact convex sets of equal volume is equality. Thus all intermediate sections are translates: $$K\cap\{r\le u\cdot x\le s\}=C+[0,s-r]v .$$ By compactness take a product neighborhood $O\times I$ of $(u,t)$ such that for every $(w,\tau)$ therein, $$\sup_{x\in K}|(w-u)\cdot x|+|\tau-t|
 <\tfrac12\min(t-r,s-t).$$ All section points lie strictly inside the slab, and for every $p\in C$ the endpoints of $p+[0,s-r]v$ have opposite strict signs of $w\cdot x-\tau$. Shrink so $w\cdot v>0$. The section is exactly the parallel projection of $C$ along $v$ onto $H(w,\tau)$. Its Jacobian is $1/(w\cdot v)$: for an orthonormal basis $e_i$ of $u^\perp$, its images are $e_i-(w\cdot e_i)v/(w\cdot v)$. Appending $v$ as the last column gives an unchanged absolute determinant of $|u\cdot v|=1$; it is also the projected Jacobian times $|w\cdot v|$. Hence $$f(w,\tau)=M/(w\cdot v).$$ The spherical gradient of $w\cdot v$ vanishes only at the two poles $\pm v/|v|$, a null set. Away from them the submersion theorem shows that the preimage of a null set under $w\mapsto M/(w\cdot v)$ is $\sigma$-null. Fubini gives the same for $f$ on the entire product neighborhood.

The union of the neighborhoods over all interior-plateau pairs admits a countable subcover. Thus this union contributes zero measure to the preimage of every null volume set. On its complement, fixed-direction monotonicity and Fubini prove the result. The hitting measure has finite positive total mass, so normalizing gives the desired probability law.

## All section dimensions

For $k<d-1$ first choose a Haar-uniform linear $(k+1)$-plane $F$ and then a Haar-uniform $k$-plane $E\subset F$. Integrate offsets $z\in F^\perp$, $q\in F\cap E^\perp$ against Lebesgue measure; the marginal $E$ is Haar and the orthogonal sum $E^\perp=F^\perp\oplus(F\cap E^\perp)$ gives $dy=dz\,dq$ for $y=z+q$. This is the invariant measure of $E+y$. For almost all hitting $z$, $K\cap(F+z)$ has interior relative to $F+z$: the boundary of the projection of $K$ is null, and every point in its interior projects from $\operatorname{int}K$. For the latter assertion, extend the ray from the projection of an interior point strictly beyond the given projected point, and take a strict convex combination of that interior point and a preimage of the extended point. Apply the hyperplane theorem in dimension $k+1$ for each such $z$, followed by Tonelli. This proves the claim in every dimension.

## Related Work

The original study (Jagt, Jongbloed, and Vittorietti 2023) identifies the plateau obstruction; its related paper (Jagt, Jongbloed, and Vittorietti 2024) repeats the question in dimension three. Gates (Gates 1987) is credited by the authors for noting that planar chord-length absolute continuity is often simply assumed; his full text was not accessible. The added argument uses angular variation of the local prism obtained from Brunn--Minkowski equality. No fixed-orientation statement follows (parallel cuts of a box can have atoms), nor boundedness of the density. Later literature and recent AI-assisted collections yielded no exact matching full theorem; no absolute priority is asserted.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the proof and its scope, including monotone inverse estimates, Brunn--Minkowski equality, prism projection Jacobian, countable subcover and flag disintegration. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-gates .csl-entry}
Gates, J. 1987. "[Some properties of chord length distributions]{.nocase}." *Journal of Applied Probability* 24: 863--74. <https://doi.org/10.2307/3214211>.
:::

::: {#ref-vdj .csl-entry}
Jagt, Thomas van der, Geurt Jongbloed, and Martina Vittorietti. 2023. "[Existence and approximation of densities of chord length- and cross section area distributions]{.nocase}." *Image Analysis and Stereology* 42: 171--84. <https://doi.org/10.5566/ias.2923>.
:::

::: {#ref-vdj2 .csl-entry}
---------. 2024. "[Stereological determination of particle size distributions for similar convex bodies]{.nocase}." *Electronic Journal of Statistics* 18: 742--74. <https://doi.org/10.1214/24-EJS2215>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-schneider .csl-entry}
Schneider, Rolf. 2014. *Convex Bodies: The Brunn--Minkowski Theory*. 2nd ed. Cambridge University Press.
:::
:::
