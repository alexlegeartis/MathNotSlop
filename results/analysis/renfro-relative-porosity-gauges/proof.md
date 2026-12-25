# Sharp relative porosity gauges and higher-dimensional intermediate sets (1995–96)

## Original questions (paraphrases)

> Can the universal relative nong-porosity gauge in Theorem 1 admit a strict multiplicative improvement? (p. 577.)

> Does Theorem 4 generalize to higher-dimensional Euclidean spaces? (p. 580.)


Dave L. Renfro, *Porosity, nowhere dense sets and a theorem of Denjoy*, Real Analysis Exchange 21(2), 572–581 (1995–96), [DOI10.2307/44152667](https://doi.org/10.2307/44152667), asks two separate questions. The first is p577, sharpness of the universal relative nong-porosity gauge in Theorem 1 and the obstruction in footnote 9. The second is p580, extension of his Theorem 4 to higher dimensions.

## Part I. Universal sharpness of Theorem 1

## Definitions
An increasing continuous gauge h:[0,∞)→[0,∞) has h(0)=0. A set F is h-porous in X at x∈F if there are positive radii r_k and centers c_k→x, with B_X(c_k,r_k)∩F=∅ and d(x,c_k)<r_k+h(r_k). Closure porosity h-cp means the condition holds also at every x∈closure F (off closure automatic); equivalently F is contained in a closed h-porous set. Thus a σ-h-cp set is covered by countably closed h-porous sets. All inequalities are strict as in source.
 
## 1. Universal elimination of ω and repair for nonproper metrics
Define \(H_0(t)=G(g^{-1}(t))+2g^{-1}(t)\), at least for sufficiently small t, extending continuously and strictly increasing beyond if needed. Then in every metric X, for every closed G-porous E as in the source, E* is Fσ and σ-H0-cp in E. No nearest-point attainment assumed.
For k≥1 put
\[
E_k^*=\{e\in E:\nexists B_X(c,R)\subset X\setminus E
  \text{ with }d(e,c)<\min(1/k,R+g(R))\}.
\]
It is relatively closed (strict inequalities make complement relatively open) and E*=∪E_k*. Fix e0∈E_k* and \(\zeta>0\). By G-porosity choose c and R>0 with B_X(c,R)∩E=∅ and \(d_0=d(e_0,c)<\min(1/(4k),\zeta/3,G(R)+R)\). Enlarge R to \(d(c,E)\) (positive, ≤d0, preserves inequalities), choosing witnesses sufficiently near e0 that the inverse g is defined at relevant arguments. Put \(t_0=\min(d_0+R,g(R))>0\). At \(t=t_0\),
\[
 t+H_0(t)>d_0+R.
\]
If t0=d0+R this is immediate; otherwise H0(t0)=G(R)+2R>d0+R. By continuity choose \(0<t<t_0\) sufficiently close that the strict inequality still holds. Choose \(\eta>0\) small so that \(t+\eta<g(R)\), \(d_0+R+\eta<t+H_0(t)\), \(3d_0+\eta<1/k\), and \(d_0+R+\eta<\zeta\). By definition of distance choose e∈E with \(d(c,e)<R+\eta\) (no exact nearest required). Then for any \(e'\in B_E(e,t)\) we have
\(d(c,e')<R+\eta+t<R+g(R)\) and also \(d(c,e')<R+\eta+d_0+R\le3d_0+\eta<1/k\), so this empty ambient ball certifies \(e'\notin E_k^*\). Furthermore \(d(e_0,e)<d_0+R+\eta<\min(\zeta,t+H_0(t))\). This is an exact H0-witness relative to E for E_k*. Each E_k* is closed H0-porous, proving the claim. It repairs an unjustified assertion in original proof that closedness alone ensures the nearest point to c is attained.
 
## 2. Compact sharpness construction
Take \(G(R)=R\) and \(g(R)=\exp(-1/R)\) for small positive R, with g(0)=0 and any continuous strictly increasing unbounded extension for large R (e.g. at 1 continue linearly). Let \(R_j=2^{-j-4}\), \(\delta_j=g(R_j)\), \(\varepsilon_j=R_j^2\), \(D_j=3R_j-\varepsilon_j\), \(j\ge0\). Then \(D_j\downarrow0\) strictly, \(0<\delta_j\ll R_j\), \(\delta_j< R_j-\varepsilon_j\).
Let \(B=\{0,1\}^{\mathbb N}\) be the compact binary sequence space with ultrametric \(d_B(x,y)=D_j\) when the sequences share exactly j initial bits, and zero on equality. For every finite binary word w of length j (including empty), let \(a_w=w0^\infty\in B\) and introduce distinct new vertices \(e_w,c_w\). Define a weighted undirected graph metric on the vertex set as follows:
- between every pair of distinct base vertices use an edge of length \(d_B\);
- \(e_w\)--\(a_w\) length \(\delta_j\);
- \(c_w\)--\(e_w\) length \(R_j\);
- from \(c_w\) to **every** \(b\in B\) in the cylinder \(B_w\), an edge of length \(2R_j-\varepsilon_j\).
Finally attach countably many degree-one vertices \(p_{w,m}\) to \(e_w\) by lengths \(t_{j,m}=\delta_j 2^{-m}\), m≥1. For these t, \(g(t)\le g(\delta_j)\le\delta_j\) since g(t)<t at sufficiently small t. Let d be the infimum of lengths of finite edge paths. No new interior points on edges are used; these are only distances via vertices.
Each gadget path between two distinct base vertices in its cylinder costs at least \(D_j\): via e_w,a_w then c_w and b costs \(\delta_j+R_j+2R_j-\varepsilon_j=D_j+\delta_j\); via two direct c_w edges costs \(4R_j-2\varepsilon_j\ge D_j\). Leaf excursions only add lengths. These costs dominate the base distances, at most D_j for two points in B_w. Every excursion from base returns to base in one gadget, so no finite path shortens base distance by the triangle inequality. Hence d restricted to B is exactly d_B. Other vertex pairs have positive distance: exiting any gadget to B costs positive distance (at least δ_j from e_w, R_j+δ_j from c_w, and t+δ_j from a leaf), traversals between gadgets must pass through B, and within a gadget all edges between distinct nonleaf vertices and individual degree-one leaf attachment lengths are positive. Thus d is a genuine metric.
Define \(E=B\cup\{e_w\}\) and \(X=E\cup\{c_w,p_{w,m}\}\). X is compact: a sequence with unbounded word length j lies at distance O(R_j) from some a_w∈B, hence has a subsequence converging in compact B; bounded word lengths give finitely many w, and infinite sequences of their leaves converge to e_w if indices grow. Base sequences already compact. E is closed because each c_w has positive distance to E, exactly R_j, and each p has positive distance to E, exactly t_{j,m}. The following exact or lower distances follow by considering the first base vertex of a path:
\[
 d(e_w,B)=\delta_j,\quad d(c_w,E)=R_j,\quad d(c_w,B)=R_j+\delta_j,\quad
 d(p_{w,m},E)=t_{j,m},\quad d(p_{w,m},B)=t_{j,m}+\delta_j.
\]
For \(c_w\), direct base edges cost \(2R_j-\varepsilon_j>R_j+\delta_j\), and via e_w costs \(R_j+\delta_j\). For e_w the direct attachment is shorter than any route via c_w. Leaves have only one edge. The distance claims are not altered by other gadgets since base is isometric and entering another gadget requires first reaching a base point.
 
## 3. Exact nong set and its original H0 porosity
For any x∈B and its prefix w of length j, c_w has \(d(x,c_w)\le2R_j-\varepsilon_j<R_j+G(R_j)\) and empty ambient ball of radius R_j relative to E. The centers converge to x as j→∞. For e_w, its leaves have \(d(e_w,p_{w,m})=t_{j,m}<t_{j,m}+G(t_{j,m})\) and radius t avoiding E. Hence E is G-porous throughout X.
At every x∈B no ambient g-witness exists: an empty ball centered c_w has radius \(r\le R_j\) and distance to x at least \(R_j+\delta_j=R_j+g(R_j)\ge r+g(r)\); one centered at a leaf has \(r\le t\), distance at least \(t+\delta_j\ge t+g(t)\ge r+g(r)\). Strict g condition always fails. The only other centers are in E and hence unusable. At e_w its leaves do give g-witnesses (positive g(t)), so \(E^*=B\) exactly. 
Also B is itself closed H0-porous relative to E: for x∈B choose e_w from prefixes; \(d(x,e_w)\le R_j+(2R_j-\varepsilon_j)=D_j\) via c_w, while \(d(e_w,B)=\delta_j\) and \(H_0(\delta_j)=G(R_j)+2R_j=3R_j\). Then \(d(x,e_w)<\delta_j+H_0(\delta_j)\), centers approach x, relative balls miss B. This answers source footnote9 strongly.

## 4. Failure of every strictly factor-smaller gauge
For any fixed ω>1 and j sufficiently large,
\[
 g^{-1}(\omega\delta_j)=\frac{R_j}{1-R_j\log\omega},\qquad
 H_\omega(\delta_j)\sim3R_j .
\]
Thus any gauge H' satisfying the source's strict-factor-improvement condition (indeed for even one fixed ω>1) has \(\delta_j+H'(\delta_j)<D_j\) eventually: δ_j/R_j→0, ε_j/R_j→0, and H'/Hω bounded by some constant <1.
Let x∈B be eventually all ones, a dense set in B. For all sufficiently long words w of length j, whether or not x belongs to B_w, \(d_B(x,a_w)\ge D_j\). If it belongs, the first bit following w is 1 unlike a_w; otherwise already differs before. Any path from e_w to x exits via a_w (cost ≥δ_j+D_j) or via c_w and a base direct edge (cost at least D_j). Thus \(d(x,e_w)\ge D_j\). Any relative empty ball of B centered e_w has radius at most δ_j. With r≤δ_j, monotonicity gives \(r+H'(r)\le\delta_j+H'(\delta_j)<D_j\le d(x,e_w)\). Relative witnesses converging to x cannot use bounded word lengths (finitely many e_w with positive distances), so B not H'-porous in E at each such x.
More strongly, suppose \(B\subset\bigcup_i F_i\) with F_i closed H'-porous in E, as would be true for σ-H'-cp. B is compact Baire, so one F_i contains a nonempty relative open subset U of B. Choose eventual-ones x∈U. Any centers c of F_i-empty relative witnesses approaching x lie outside B for all sufficiently close c, since U⊂F_i and U is a B-neighborhood. Thus c=e_w with j→∞. Since \(d(a_w,e_w)=\delta_j=d(e_w,B)\le d(e_w,x)\), attachment a_w also approaches x, hence belongs to U⊂F_i eventually. Therefore each witness radius ≤δ_j. The same strict inequality obstruction shows F_i not H'-porous at x, contradiction. Thus \(B\) is not σ-H'-cp in E. 
This example refutes universal strict factor improvement demanded at p577, even for compact X. While removal of ω is always possible by part1, for our gauges \(H_\omega(t)/H_0(t)\to1\) as t→0 for every fixed ω>1. Hence H0 is genuinely best at the multiplicative scale in general. No claim that H0 is sharp for every individual pair g,G or in geodesic spaces; author's Theorem2 gives stronger particular cases.

## Part II. Higher-dimensional Theorem 4 extension

## 1. Exact gauge theorem and characterization in proper metric spaces
Let \(X\) be a proper metric space (closed bounded sets compact), \(F\) closed nowhere dense, and \(h\) a gauge as above. Write \(X'\) for the nonisolated points. There is a closed nowhere dense \(E\subset X\) containing F and making F h-porous relative to E **if and only if** F has h-witnesses with centers in \(X'\setminus F\) at each x. Necessity: a nowhere dense E cannot contain an isolated point of X, and by the relative ball identity each E witness is an X witness. In particular every closed h-porous F in a proper metric space without isolated points has such E. The same holds for mere relative nowhere density if each x∈F is a limit point of \(X'\setminus F\).
Sufficiency: If F empty take E empty. Fix basepoint o∈X and set \(K_n=F\cap\overline B(o,n)\), compact. For each \(x\in K_n\) choose a witness \(c_{n,x}\in X'\setminus F\), \(r_{n,x}>0\) satisfying \(d(x,c_{n,x})<1/n\) and \(d(x,c_{n,x})<r_{n,x}+h(r_{n,x})\). By strict inequalities, the same ball witnesses these two bounds on an open relative neighborhood of x. Compactness gives a finite subcover, and retain just its centers. Let D be the union of the finite selections over n. Every retained center at stage n is at distance <1/n from F. Thus D is locally finite on X\F: at any point off F, a small neighborhood has positive distance from F, and only finitely many stages can meet it. \(E=F\cup D\) is closed. On X\F it consists locally of finitely many nonisolated points of X, hence has empty interior there; since F has empty interior, E is nowhere dense. For each x∈F and all sufficiently large n, x∈K_n and at least one retained witness has center within 1/n satisfying the same h bound. The relative ball identity proves h-porosity in E with no loss in h.
For countably many fixed gauges \(h_i\) for which F is globally h_i-porous via nonisolated centers, at stage n take finite subcovers for all i≤n. Likewise a prescribed point-dependent function G:F→H can be used if x↦G(x)(r) is lower semicontinuous for each fixed r>0; the witness inequality still defines an open neighborhood. These are simultaneous extensions, not a claim for arbitrary discontinuous G. For mere nowhere density replace the h-ball inequalities with just d(x,c)<1/n, taking c∈X'\F. 
The proper-space isolated-point restriction is real: \(X=\{0\}\cup\{1/n:n\ge1\}\), \(F=\{0\}\) has very strong h-porosity via isolated points but any closed nowhere dense E containing it must equal F (all others isolated), so F is not relatively nowhere dense. For explicit h(t)=t, take c=1/n,r=1/n; B_X(c,r) misses F and d(0,c)<2r. Thus the proper-space criterion is exact.
 
## 2. Simultaneous quantitative preservation of ordinary lower and upper profiles
Let \(X\) be a proper geodesic metric space without isolated points, \(F\ne\emptyset\) closed nowhere dense, \(\omega:(0,\infty)\to(0,1/2]\) nondecreasing with \(\omega(t)\to0\) as t→0. We construct \(E\) closed nowhere dense, containing F, such that for every x∈F and R>0,
\[
 (1-\omega(R))\,D_X(x,R)\le D_E(x,R)\le D_X(x,R),
\]
where the explicit center-constrained hole profile is
\[
 D_Y(x,R)=\sup_{\substack{c\in Y\\ d(c,x)\le R}}
 \min\bigl\{d(c,F),R-d(c,x)\bigr\},\qquad F\subset Y\subset X.
\]
Use the common ambient metric and distance to F; this avoids the ambiguity of set inclusion of balls in a disconnected relative space. For positive radii this is the usual search for a disjoint ball under the center-distance-plus-radius bound ≤R. In particular all normalized limsup and liminf profiles \(D_Y(x,R)/R\) agree exactly as \(R\downarrow0\).
Construction: for each integer j, use the distance layer \(L_j=\{c:2^{-j-1}\le d(c,F)\le2^{-j}\}\). Choose a maximal \(\omega(2^{-j-1})2^{-j-1}\)-separated subset D_j of L_j (empty layer ignored). Such a net covers L_j within that mesh; properness ensures each separated set is locally finite. Let \(D=\bigcup_jD_j\). It is locally finite off F because in any bounded compact neighborhood at positive distance from F only finitely many layers enter. Set E=F∪D, closed nowhere dense by the preceding argument.
For any c with \(d(c,F)>0\), \(d(c,x)\le R\) and positive \(r=\min\{d(c,F),R-d(c,x)\}\), first if necessary move c toward x along a geodesic. If \(d(c,F)>R-d(c,x)\), the continuous difference \(d(y,F)-(R-d(y,x))\) is negative at x and positive at c; it vanishes at some c_0 on the segment. Then \(r_0=d(c_0,F)=R-d(c_0,x)\ge R-d(c,x)=r\). Otherwise set c_0=c, \(r_0=d(c,F)=r\). In both cases \(r_0>0\), \(d(c_0,x)+r_0\le R\), \(r_0\le R\). Choose its layer j and a net point y∈D_j within \(\omega(2^{-j-1})2^{-j-1}\le\omega(R)r_0\). By Lipschitzness of distance,
\[
 d(y,F)\ge(1-\omega(R))r_0,\qquad
 R-d(y,x)\ge(1-\omega(R))r_0.
\]
In particular y lies in B(x,R), and the min is at least \((1-\omega(R))r\). Take supremum; the opposite bound is automatic since E⊂X. This proves the quantitative claim. Union with the countably many fixed-h witnesses from part 1 (a locally finite union of two sets off F) preserves both conclusions.
This implies equality of usual upper/lower porosity in all Euclidean dimensions in the standard center-ball convention. If one uses relative containment of balls literally with no center-distance constraint in E, then a different profile may be larger simply because E is sparse; no claim in that convention. In Renfro's specific h definition, linear h(t)=bt is equivalent to hole-radius/center-distance ratio >1/(1+b) along witnesses. The same net directly approximates this ratio: for c→x, y within εd(c,F), \(d(y,F)/d(x,y)\ge (1-\varepsilon)d(c,F)/(d(x,c)+\varepsilon d(c,F))\), uniform tending to the original ratio. Exact strict marginal h-porosity at the threshold is supplied for each preassigned globally applicable h by part 1, rather than confusing limit equality with strict witness preservation.
 
## 3. Perfect E with zero-dimensional addition in Euclidean space
In X=R^n, n≥1, use both constructions combined (any required fixed gauge families and all profiles). Every x∈F is a limit of net centers D because F nowhere dense, c∈F^c can approach x, \(d(c,F)\le |c-x|\), and its net point y differs by at most d(c,F)/2. For every selected center z∈D replace its singleton by a compact perfect Cantor set C_z of Hausdorff dimension zero containing z inside \(B(z,\min(1,d(z,F)/10))\); standard two-branch construction with lengths decreasing super-exponentially gives such a set in a line segment. The family of clusters is locally finite off F: a cluster meeting a bounded compact set at distance≥δ from F has center bounded within one and distance from F ≥δ/(1.1), since its radius ≤d(z,F)/10. The selected centers have that local finiteness. Now \(E'=F\cup\bigcup_z C_z\) is closed nowhere dense (finite union of closed nowhere dense Cantor sets locally off F), perfect (each z in cluster nonisolated, and every x∈F approached by net centers), and \(E'\setminus F\) has Hausdorff dimension zero by countability. All previous porosity conclusions remain true because enlarging E within X adds centers without changing the metric-distance to F. Thus Hausdorff dimension is preserved, and all prescribed h and normalized lower/upper profiles coexist in the same perfect closed nowhere dense E'.

## Scope

Renfro's Theorem 2 gives special stronger one-dimensional gauges, which are outside the universal sharpness claim. The fixed-gauge Theorem 4 extension does not claim arbitrary discontinuous variable gauges or the exact bilateral property in all dimensions. The profile result uses the explicit center-constrained definition. No absolute novelty for the earlier ingredients is asserted.

## AI Usage

Research led by OpenAI Dot.

## AI Reviewers

An OpenAI Dot research agent derived the constructions and proofs. A separate OpenAI Dot parent independently checked both exact questions and the metric, Baire, finite-cover, profile, and Cantor-cluster arguments. No human verification or formalization is claimed.


## Related Work

The original one-dimensional refinements and classical porosity definitions are credited. Searches of later work through 2026 and Left to Solve did not identify a matching complete answer. No absolute priority claim is made.

