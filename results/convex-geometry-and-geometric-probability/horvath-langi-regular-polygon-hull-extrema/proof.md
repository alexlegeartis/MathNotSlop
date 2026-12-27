::: slopquestion
Does the regular $m$-gon $P_m$ realize the three minimizing values $t_m=c^{\mathrm{tr}}(P_m)$, $p_m=c_0(P_m)$, and $l_m=c_1(P_m)$ for every $m\ge3$? The three functionals maximize normalized convex-hull area over intersecting copies obtained by translation, point reflection, and line reflection, respectively.
:::

# The three functionals

For a planar convex body $K$ with positive area $A(K)$, the original paper [@horvathlangi2014] defines $$c(K\mid\mathcal S)=
 \max_{\substack{K'\cap K\ne\varnothing\\K'=\sigma(K),\,\sigma\in\mathcal S}}
 \frac{A(\operatorname{conv}(K\cup K'))}{A(K)}.$$ Use $c^{\mathrm{tr}},c_0,c_1$ when $\mathcal S$ consists of translations, reflections in points, or reflections in lines, respectively. The quantities $t_m,p_m,l_m$ are their respective minimizing values over convex $m$-gons. We will not require the minima to exist among polygons with exactly $m$ genuine vertices; the strict comparison also disproves the identities if one interprets them as infima.

::: theorem
**Theorem 1**. *Let $P_{12}$ be the regular dodecagon with circumradius one. There is a genuine centrally symmetric dodecagon $K$ such that $$c^{\mathrm{tr}}(K)=c_0(K)\le c_1(K)<\frac73
  =c^{\mathrm{tr}}(P_{12})=c_0(P_{12})=c_1(P_{12}).$$ In particular each of the three proposed equalities in Problem 1 is false at $m=12$.*
:::

# Width-product formulas for centrally symmetric bodies

Write $w_K(u)$ for width in the direction of a unit vector $u$, and $u^\perp$ for a perpendicular unit vector. We show that when $K=-K$, $$\tag{1}
 c^{\mathrm{tr}}(K)=c_0(K)\le c_1(K)
  =1+\frac{\max_u w_K(u)w_K(u^\perp)}{A(K)}.$$ The translation and reflection-maximum reasoning is closely related to the original paper's reflection-cylinder identity (proof of Theorem 4); we include the details in the plane.

First, the translate $K+x$ intersects $K$ exactly when $x\in K-K=2K$. Since $\operatorname{conv}(K\cup(K+x))=K+[0,x]$, slicing along lines parallel to $x$ gives area $A(K)+|x|w_K(u^\perp)$ where $x=|x|u$. Here $|x|\le2h_K(u)=w_K(u)$. Further, reflection in $p$ gives $2p-K=K+2p$, so for central $K$ it ranges over precisely the same copies as translation. This proves the asserted equality and upper bound in (1) once the formula for $c_1$ is established.

Fix the reflection-line normal $u$ and use coordinates with $u$ vertical, $u^\perp$ horizontal. Put $h=h_K(u)$. Reflection in $y=s$ gives an intersecting copy exactly when $-h\le s\le h$: if a point is common to the copies, it and its mirror are in $K$, so their midpoint is in $K$ on the line; conversely a point of $K$ on the line is fixed. Now $R_s(K)=R_0(K)+2su$, so the horizontal projection of the hull is independent of $s$. At each fixed horizontal coordinate, its top ordinate is the maximum of affine functions of $s$ and its bottom ordinate the minimum of affine functions of $s$: represent hull points by $(1-\tau)a+\tau R_0(b)+2\tau su$, $a,b\in K$, $0\le\tau\le1$, with the fixed horizontal coordinate constraint independent of $s$. Thus the vertical slice length, and its integrated area, are convex functions of $s$. The maximum for $-h\le s\le h$ is attained at a supporting line $s=\pm h$.

Write $\alpha(x),\beta(x)$ for the bottom and top ordinates of $K$ over the horizontal projection interval. At $s=h$ the hull's slice is exactly $[\alpha(x),2h-\alpha(x)]$: it contains this segment between the two extremes of the reflected copies, and the set of all such segments is convex by convexity of $\alpha$ and contains both copies. Central symmetry gives $\beta(x)=-\alpha(-x)$ over the symmetric interval. Hence $$A(\operatorname{conv}(K\cup R_h(K)))=
 \int(2h-2\alpha(x))\,dx=A(K)+2h\,w_K(u^\perp).$$ This is $A(K)+w_K(u)w_K(u^\perp)$, equally valid at $s=-h$. Maximizing over $u$ completes (1).

# Regular dodecagon versus regular decagon

The unit-circumradius regular dodecagon $P_{12}$ has area $$A(P_{12})=6\sin(\pi/6)=3.$$ All widths are at most two and both horizontal and vertical widths are two, because the polygon has vertices at all four axis endpoints. Thus (1) gives $c_1(P_{12})=1+4/3$. The translation vector $(2,0)\in2P_{12}$ attains this same bound, proving $c^{\mathrm{tr}}(P_{12})=c_0(P_{12})=c_1(P_{12})=7/3$.

Let $$Q=\operatorname{conv}\{(\cos(j\pi/5),\sin(j\pi/5)):0\le j<10\},$$ the regular decagon of circumradius one. It has area $5\sin(\pi/5)$. By its rotational and reflection symmetries, the direction $u$ can be taken to make angle $0\le\theta\le\pi/10$ with a vertex ray. The angular distances to the nearest vertex ray of $u$ and its perpendicular are then $\theta$ and $\pi/10-\theta$. Consequently $$\max_u w_Q(u)w_Q(u^\perp)
 =4\max_{0\le\theta\le\pi/10}
       \cos\theta\,\cos(\pi/10-\theta)
 =4\cos^2(\pi/20),$$ using the product-to-sum identity at the last step. The following loose rational estimates certify a strict gap without relying on numerical trigonometry: $$\frac{2236}{1000}<\sqrt5<\frac{2237}{1000},\quad
 \sin(\pi/5)=\frac{\sqrt{10-2\sqrt5}}4>\frac{587}{1000},$$ $$\cos(\pi/10)=\frac{\sqrt{10+2\sqrt5}}4<\frac{952}{1000},
 \qquad
 \cos^2(\pi/20)=\frac{1+\cos(\pi/10)}2<\frac{976}{1000}.$$ Each radical estimate follows by squaring the positive rational bounds. It follows that $$A(Q)>2.935,\qquad \max_u w_Q(u)w_Q(u^\perp)<3.904.$$ The decagon already has smaller quotients than the dodecagon; the next step supplies the required exact number of vertices.

# A genuine twelve-vertex witness

Take $\varepsilon=1/100$ and set $$K=Q\cap\{(x,y):|x|\le1-\varepsilon\}.$$ Only the original opposite vertices $(1,0),(-1,0)$ are removed, because every other vertex has $|x|\le\cos(\pi/5)=(1+\sqrt5)/4<0.81$. Each cut replaces one vertex by two distinct interior points of the incident edges; all eight remaining original vertices preserve their strict corners. Thus $K=-K$ has exactly twelve genuine vertices and positive area.

Each removed triangular cap has height $\varepsilon$ and base length $2\varepsilon\sin(\pi/5)/(1-\cos(\pi/5))=2\varepsilon\cot(\pi/10)$. Its area is $\varepsilon^2\cot(\pi/10)$. Since $\sin(\pi/10)=(\sqrt5-1)/4>1/4$ and $\cos(\pi/10)<1$, we obtain $\cot(\pi/10)<4$. Therefore $$A(K)=A(Q)-2\varepsilon^2\cot(\pi/10)
 >2.935-0.0008=2.9342.$$ Widths can only decrease by truncation, so $$\frac{\max_u w_K(u)w_K(u^\perp)}{A(K)}
 <\frac{3.904}{2.9342}<\frac43,$$ where the final strict comparison is $11.712<11.7368$. Formula (1) proves the theorem.

# Scope and related work

The three universal minimizing-value identities in Problem 1 of the 2013 preprint were reiterated by Horváth in a 2015 preprint (Problem 3.1) and the published 2018 chapter [@horvath2018]. The same explicit $12$-gon disproves all three. We do not determine their true minimizing values or characterize actual minimizers. In particular we do not claim a new answer to the separate equality-case sentence in the original problem (the paper's Theorem 5(1) already establishes $c^{\mathrm{tr}}=3$ for every quadrangle, excluding literal general uniqueness in that case). The classical area identities used above are credited to the original paper; the new ingredient is the strict polygonal comparison and nondegenerate truncation. No earlier direct counterexample was located in the targeted literature and public problem-answer archive searches.

# AI Usage {#ai-usage .unnumbered}

The independent counterexample, rigorous rational comparison, source crosswalk, priority screening, and manuscript were carried out by OpenAI Dot (Astra research agent). No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot agent independently checked the original problem scope, reflection-offset convexity, support-line slice area formula, point-reflection equivalence, width product and truncation margin, and the twelve-vertex construction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
