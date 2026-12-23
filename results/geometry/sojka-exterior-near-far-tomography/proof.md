# Original question

Sójka’s 2010 paper (Sójka 2010, 201) gives determination criteria for infinity-chord data at interior sites.

> Can the interior-site assumption in Theorem 1.20, Corollary 1.22 and Theorem 1.24 be dropped? *[Sójka (2010), Problem 2.2, p. 201, paraphrase](https://www.degruyterbrill.com/document/doi/10.1515/dema-2010-0117/pdf?licenseType=open-access#page=15)*

He also asks about sites disjoint from the body, noting Soranzo’s exterior example (Soranzo 1998, Example 2.1). With Sójka’s signed endpoints, an exterior minus datum is the *negative* of the first-contact distance on the unique meeting ray. A plus datum is the last-contact distance. Both vanish on misses; the direction of the meeting ray is not given.

# Finite classification by orientation

Assume $n\ge2$ and a nonempty finite set of exterior sites. At site $p$, the lines meeting the body lift to two opposite spherical components. Indeed the directions of the meeting rays form a compact connected set in an open hemisphere, by projecting the convex body radially from $p$ and using strict separation. The other component is its negative. Both are known from the measured lines.

Choose one component per site; at most $2^{|P|}$ orientation choices result. Write $a_p(u)$ for measured first-hit distance on its chosen ray for a minus datum, or $b_p(u)$ for last-hit distance for a plus datum. For each datum, define a set $F_p$ of its tips $p+a_p(u)u$ or $p+b_p(u)u$, respectively. Define the outward allowed envelope $E_p$ for a first datum and the inward allowed envelope for a last datum by $$\{p+tu:t\ge a_p(u)\},\qquad \{p+tu:0\le t\le b_p(u)\},$$ respectively, in both cases ranging over the selected $u$. In the true orientation, the first is $p+[1,\infty)(K-p)$, a closed convex shadow, and the last is $\operatorname{conv}(\{p\}\cup K)$. The opposite envelopes are their reflections in $p$, hence also closed and convex. Closedness of the first follows from strict positive distance from $p$ to $K$, which keeps dilation factors bounded on bounded parts of the shadow. Its convexity follows by factoring a convex combination with the mean dilation factor and using convexity of $K-p$.

For a fixed orientation $s$, let $L_s$ be the closed convex hull of all its tips from all data, and $U_s$ the intersection of its allowed envelopes. The realizing bodies are exactly all compact convex bodies of nonempty interior in at least one sandwich $L_s\subset M\subset U_s$. To see necessity for arbitrary competitors, $M\setminus\{p\}$ is connected when $n\ge2$ (use an interior detour avoiding $p$). For plus data, every point distinct from $p$ therefore projects to one of the two allowed components, all to the same one. For minus data, a negative measured value forces $p$ outside $M$ and each point projects to a measured direction, again in one component. Measurements then force all its tips and forbid any point outside the envelopes. Conversely, the sandwich supplies each recorded tip and forbids points before the first or beyond the last, as appropriate, and no new directions can occur. A plus-only alternative can touch a site, since the common point of the rays has distance zero; the criterion allows this.

A sandwich is nonempty as a solution branch exactly if $L_s\subset U_s$ and $U_s$ has nonempty interior: adjoin a small simplex in $U_s$ to the bounded tip hull. It has a unique body exactly if $L_s=U_s$ is full dimensional. Otherwise a full-dimensional lower hull can be augmented by a point of $U_s\setminus L_s$, or a lower-dimensional lower hull can be augmented by small simplexes of different thickness. Uniqueness overall is equivalent to all nonempty branches being singleton branches with the same body.

# The optimal fixed array



**Theorem 1**. *For $n\ge2$, exactly $n+1$ fixed sites outside the unit ball are necessary and sufficient to determine all convex bodies inside it using only first contacts. The same number is optimal using only last contacts. For sufficiency, competitors need not be known to stay in the ball or to avoid a plus-only site.*



For the upper bound use $p_j=R u_j$, where the $u_j$ are the unit vertices of a regular simplex centered at zero, and $R=10(n+1)$. Their hull contains the ball of radius $R/n$. Any point $z$ of any realizing body lies in the double tangent cone of the unit ball from each $p_j$, since its line to $p_j$ must meet the measured body (the apex causes no exception). With $\tau=(R^2-1)^{-1/2}$ this says $$\|\operatorname{proj}_{u_j^\perp}z\|
 \le\tau\,|z\cdot u_j-R|.$$ The regular simplex frame identity $\sum_j u_ju_j^{\mathsf T}=(n+1)I/n$ ensures some $j$ has $|z\cdot u_j|\le\|z\|/\sqrt n$. Setting $c=\sqrt{1-1/n}$ gives $\|z\|\le\tau R/(c-\tau)<R$. Hence every competitor takes the inward orientation at every site.

At each boundary point $x$ of the measured body, take a unit outer support normal $v$. The source hull contains the ball of radius $R/n>1$, so some source is strictly above the plane at $x$ and some strictly below it. On the first source’s line to $x$, all earlier points are strictly outside the supporting halfspace; on the second one’s line all later points are outside. Thus every boundary point is recorded as a tip with either measurement type. The forced orientation ensures that each tip is on the boundary of every competitor. Its boundary therefore contains $\partial K$. It contains $K=\operatorname{conv}(\partial K)$, and the endpoints on rays from an interior point of $K$ cannot extend past the common boundary, so it equals $K$.

For the lower bound suppose at most $n$ sites are fixed. Their affine span is proper. Choose an interior point $c$ of the unit ball off this span, so $(p-c)\cdot v\ge h>0$ for all sites and some unit $v$. Take a small ball $B(c,\epsilon)$ inside the unit ball with $\epsilon<h/4$. For an endpoint $x$ of this ball on a ray from $p$, the sign of $(p-x)\cdot(x-c)$ distinguishes a strictly near endpoint (positive) from a strictly far one (negative), by the quadratic along the ray. A small cap near $c+\epsilon v$ consists of strictly near endpoints for all sites. Shaving it keeps every last endpoint and adds none, giving another body with the same plus data. A cap near $c-\epsilon v$ is strictly far for all sites; shaving it similarly keeps all minus data. This proves sharpness for each sign, not an optimal count for mixed or body-dependent placement.

# Why the interior criteria cannot be reused

At any exterior site the reflection intersection $K\cap(2p-K)$ is empty. Furthermore the signed radial comparison in Sójka’s Definition 1.5 gives an empty strict-near set and the whole boundary as the strict-far set. The regular-simplex minus array determines the unit ball nonetheless, so neither the intersection-hull criterion nor the strict-near density criterion extends unchanged. For a single exterior plus site a body and its distinct reflection share the data although the strict-far set already is the entire boundary. This also disproves the unchanged plus criterion.

# Related Work

Soranzo’s 1998 exterior Example 2.1 treats two sites under particular geometric conditions; his interior determining sites can depend on the unknown body (Soranzo 1998). Soranzo and Sójka (Soranzo and Sójka 2006) treat other mixtures of chord data. Our exterior classification permits unknown orientations and unrestricted convex competitors, and the fixed-array bound is uniform over the known ball. Targeted searches through December 2026 found no exact prior for these statements; we make no firstness claim. The interior-source characterization is separate.

# AI Usage

OpenAI Dot developed the orientation-envelope classification and the optimal fixed-array upper and lower bounds. No numerical computation is used.

# AI Reviewers

An independent OpenAI reviewer checked the signed endpoint conventions, the original interior-only criteria, the orientation and envelope equivalences, and the sharp upper and lower bounds for a fixed exterior array.



9 G. Sójka, *Determination of convex bodies by $-\infty$-chord functions*, Demonstratio Math. 43 (2010), 187–202, [doi:10.1515/dema-2010-0117](https://www.degruyterbrill.com/document/doi/10.1515/dema-2010-0117/html). A. Soranzo, *Determination of convex bodies from $\pm\infty$-chord functions*, Rend. Ist. Mat. Univ. Trieste 30 (1998), 129–139, [paper](https://rendiconti.dmi.units.it/volumi/30/10.pdf#page=3). A. Soranzo and G. Sójka, *Some results about $+\infty$-, $-\infty$- and $i$-chord functions*, Demonstratio Math. 39 (2006), 183–194, [record](https://arts.units.it/handle/11368/1701021).







Sójka, Grzegorz. 2010. “Determination of Convex Bodies by $-\infty$-Chord Functions.” *Demonstratio Mathematica* 43: 187–202. <https://doi.org/10.1515/dema-2010-0117>.





Soranzo, Alessandro. 1998. “Determination of Convex Bodies from $\pm\infty$-Chord Functions.” *Rendiconti Dell’Istituto Di Matematica Dell’Università Di Trieste* 30: 129–39. <https://rendiconti.dmi.units.it/volumi/30/10.pdf>.





Soranzo, Alessandro, and Grzegorz Sójka. 2006. “Some Results about $+\infty$-, $-\infty$- and $i$-Chord Functions.” *Demonstratio Mathematica* 39: 183–94. <https://arts.units.it/handle/11368/1701021>.




