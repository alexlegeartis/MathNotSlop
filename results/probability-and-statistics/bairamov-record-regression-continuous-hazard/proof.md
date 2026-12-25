# Adjacent-record regression without absolute continuity (2005)

## Original question

Theorem 1 of (Bairamov, Ahsanullah, and Pakes 2005) assumes an absolutely continuous law and a continuously differentiable observable satisfying condition (4). After that theorem (p. 545) the authors write

> “We conjecture that the absolute continuity assumption is unnecessary.”

Equations (2)–(3) use the canonical Stieltjes bridge at every endpoint pair in the distribution interval.

## Rigidity at all endpoints

Let $F$ be a nondegenerate continuous cdf with extremities $\ell,r$, $I=(\ell,r)$, and $B=-\log(1-F)$ on $I$. Let $h\in C^1(I)$ be nonaffine, and put $K(x)=\int_{x_0}^x h'(t)\,dB(t)$, oriented. Assume that whenever $u<v$ and $B(v)>B(u)$, $$\frac{K(v)-K(u)}{B(v)-B(u)}
 =\frac{h(v)-h(u)}{v-u}.$$ Then $F$ is shifted exponential. Conversely the equality holds when $B$ is affine.

Cross-multiplication also holds for $B(v)=B(u)$ by monotonicity of $B$. For $u<v<w$ put $L=v-u$, $R=w-v$ and write $a,b$ for adjacent secant slopes of $h$, $c,d$ for those of $B$. Additivity gives $$Lac+Rbd=(Lc+Rd)(La+Rb)/(L+R).$$ Hence $(a-b)(c-d)=0$. Choose three noncollinear points on the graph of $h$; the corresponding $B$-values are collinear. Every additional point forms a noncollinear $h$-triple with at least one pair of the chosen points, so all $B$-values lie on that same affine line. The argument works on any subset where the pair identities hold. On $I$, $B(\ell+)=0$ and $B(r-)=\infty$ force positive slope, finite $\ell$ and infinite $r$. This removes absolute continuity.

## The almost-sure interpretation

The hazard transform of a continuous cdf gives a unit exponential observation. Transformed upper records have independent exponential increments. Given the hazard values $A<C$ of records $n-1,n+1$, the middle hazard is uniform on $(A,C)$; the inverse hazard quantile gives the Stieltjes bridge. The endpoint hazard pair has strictly positive density on $0<A<C$. Let $S$ be the closed support of $F$. Every pair in $S\cap I$ with distinct hazard values belongs to the support of the joint endpoint law: disjoint neighborhoods with ordered hazard images have positive $dB$ mass. Since the cross-multiplied discrepancy is continuous for $u<v$, almost-sure equality implies the pair identity on all of $S\cap I$ (equal hazard values are automatic).

Thus either $h|_{S\cap I}$ is affine or $B|_{S\cap I}$ is affine. In the latter case the slope is positive since the support hazard values span $(0,\infty)$; an interior gap would have endpoints of equal hazard, impossible. Hence $S\cap I=I$ and the previous theorem applies. Conversely if $h$ is affine on $S\cap I$, differentiability along its nonisolated support points gives the same constant derivative there, so the identity holds almost surely. This proves the dichotomy.

Let $F$ be the standard Cantor distribution on $[0,1]$. On each complementary gap $(a,b)$ set $h(x)=(x-a)^2(b-x)^2$, and $h=0$ on the Cantor set. This is $C^1$ because both $h$ and $h'$ vanish at the gap endpoints and their magnitudes are bounded by constants times the distance to the support squared and the distance, respectively. On every gap, $xh'(x)-h(x)$ is a nonzero polynomial (otherwise $h$ is linear there), so its zero set is finite. The Cantor set has measure zero, hence the original condition (4), $h'(x)\ne(h(x)-h(0))/x$ Lebesgue-a.e., holds. Nevertheless both sides of the conditional identity vanish almost surely, and $F$ is not exponential. This does not satisfy the canonical all-endpoint identity.

## Related Work

The exponential record transform and bridge formula are prior. Yanev–Ahsanullah–Beg (Yanev, Ahsanullah, and Beg 2008) study related nonadjacent and transformed identities, retaining absolute continuity in their main theorem and stronger nonvanishing conditions in the transformed treatment. We treat a single adjacent $C^1$ test, not arbitrary nonadjacent rigidity. Searches through December 2026 found no matching unrestricted treatment, not a claim of priority.

## AI Usage

OpenAI Dot developed the secant rigidity, support classification and Cantor example. A separate root review checked the algebra and support arguments.

## AI Reviewers

The mathematical and source review was performed by OpenAI Dot; no human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-original" class="csl-entry">

Bairamov, I., M. Ahsanullah, and Anthony G. Pakes. 2005. “<span class="nocase">A characterization of continuous distributions via regression on pairs of record values</span>.” <https://dm.ieu.edu.tr/Ism/aust.pdf#page=3>.

</div>

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-yanev" class="csl-entry">

Yanev, George, Mohammad Ahsanullah, and Mohammad Beg. 2008. “<span class="nocase">Characterizations of probability distributions via bivariate regression of record values</span>.” *Metrika* 68: 51–64. <https://doi.org/10.1007/s00184-007-0142-7>.

</div>

</div>
