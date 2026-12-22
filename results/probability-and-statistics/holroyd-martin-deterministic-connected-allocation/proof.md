# Original question

Holroyd and Martin constructed fair allocations with bounded connected cells using random shifts independent of the process. They left open the existence of

> “a translation-invariant fair allocation with bounded connected cells in $\mathbb R^2$ that is a deterministic function of the Poisson process.” *[Holroyd and Martin, p. 2](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/12/alloc.pdf#page=2) (Holroyd and Martin 2015)*

As in their definition, a null set of sites may remain unallocated; every nucleus must be assigned to itself.



**Theorem 1**. *There is a measurable translation-equivariant function of a homogeneous unit-intensity planar Poisson process $\Pi$ that assigns every nucleus an area-one closed polygonal Jordan region containing it in its interior and no other nucleus. Any two regions are at positive distance, and their union has full Lebesgue measure almost surely.*



We do not claim a diameter-tail bound or local finiteness of the final family.

# Local geometry

Let $U$ be a bounded connected open planar set of area greater than one, and let $x\in U$. There is an area-one polygonal Jordan region compactly contained in $U$, with $x$ in its interior, avoiding any prescribed finite set of other points. Here and below a closed Jordan region includes the boundary. Removing the prescribed points leaves $U$ polygonally path-connected. Choose a compact subset of what remains of area greater than one, cover it by finitely many small closed balls therein, and join their centers to $x$ by polygonal paths therein. A sufficiently fine square grid has a finite edge-connected family of tiles covering this connected compact set, with every closed tile still inside the punctured set. For example take all tiles meeting the compact set: tiles sharing a vertex of the compact set can be joined through the full star of that vertex. Choose the grid offset so that $x$ is interior to its tile, whose area is less than one.

Keep the tile of $x$ whole, replace each other tile by its centered square of relative side $t\in(0,1)$, and attach rectangular corridors of width $t$ times the mesh through edges of a spanning tree of the tile family. The corridors meet their assigned squares along faces; adding the squares and corridors in tree order gives a Jordan region. This is the grid-and-tree construction of (Holroyd and Martin 2015, Lemma 2). Its area changes continuously from that of the root tile to that of the original tile family as $t$ increases from zero to one. Choose a value with area one. Use the first admissible finite grid data in an enumeration of rational meshes and rational offsets relative to the patch center. This implements the choice deterministically and covariantly under translations.

A finite collection of disjoint closed polygonal Jordan regions strictly inside a connected open set does not disconnect it: route paths along thin outer polygonal collars of the obstacles. More generally, suppose $P$ is convex and open and the old regions have diameters at most $D$. All free points of $P$ at distance greater than $D$ from $P^c$ lie in a single component of the free space, provided only finitely many old regions meet $P$. The segment between two such points stays in the eroded convex set. Every old region it meets lies strictly inside $P$, so use disjoint outer collars inside $P$ and avoid the other old regions. This works even if some old regions meet the boundary of $P$.

# Large patches and counting

For fixed deterministic $a>0$, use as markers those Poisson points having no other point within distance $2a$. These markers are separated by $2a$ and have intensity $\lambda=e^{-4\pi a^2}$ by the Poisson insertion formula. They exist almost surely: widely separated balls give independent positive-probability trials for one isolated point. For deterministic $M\geq a$, intersect each marker’s Voronoi cell with a square of side $2M$ centered at that marker, and take its interior $P_p$. These disjoint convex patches contain the open $a$-balls about their centers. For fixed $a$, their uncovered area density $u$ tends to zero as $M$ grows, since every location has a nearest marker and ties are Lebesgue-null.

Write $g(x)=\sup_p\operatorname{dist}(x,P_p^c)$, and $B_s=\{g\le s\}$. Let $b_s$ be its area density and $\rho_s$ the intensity of nuclei in it. The function $g$ is $1$-Lipschitz. Homothety about a marker by $1-s/a$ maps its open patch into depth greater than $s$ for $0<s<a$. Thus the collar has relative area at most $2s/a$ in each patch. Summing by stationary mass transport gives $$b_s\le u+2s/a. \tag{1}$$ The same bound for $s=0$ holds by definition. For a test square $Q$ of side $h$ and corner $z$, put $\delta=\sqrt2h$. If $Q$ meets $B_s$, then $g(z)\le s+\delta$. Cauchy–Schwarz using the unconditional Poisson second moment gives $$\rho_s\le \frac{(\mathbb E\Pi(Q)^2)^{1/2}}{h^2}\sqrt{b_{s+\delta}}
   =\sqrt{1+h^{-2}}\sqrt{b_{s+\delta}}. \tag{2}$$

Let $d$ denote the mean per unit area of the total patch discrepancy $\sum_p|\Pi(P_p)-|P_p||$, with each summand recorded at $p$. For the proof only, introduce a grid of side $h$ with an independent uniform phase. Each grid tile contained in a patch contributes at most $|\Pi(Q)-h^2|$ to that patch, and is charged at most once. The pieces of partially intersecting tiles inside each patch lie in its $\delta$-collar. Their area plus their point count bounds their contribution to the absolute discrepancy. These pieces are disjoint over patches and tiles. Sending the charges to the patch centers and taking stationary intensities therefore gives $$d\le h^{-1}+b_\delta+\rho_\delta. \tag{3}$$ Here the full-tile term uses $\mathbb E|\mathrm{Pois}(h^2)-h^2|\le h$. There is no assumption of independence between a patch and the points it contains. The grid in this paragraph plays no part in the allocation.

# Allocation and exhaustion

At each stage let $D$ be a deterministic bound for the diameters of all earlier cells, initially zero. Use fresh deterministic scale parameters $h,a,M$, with $a>D$, to form the patches above from the same Poisson process. Work separately inside each patch $P$. Finitely many old cells meet $P$, since their distinct nuclei lie in its bounded $D$-neighborhood. Let $U$ be the free component containing the free core of depth greater than $D$, or empty if that core is empty.

Write $A=|P|$, $N=\Pi(P)$, and let $r$ be the number of old cells wholly contained in $P$. They account for exactly $r$ units of area and $r$ nuclei. Any part of another old cell lying in $P$ is in its $D$-collar, as is every free point outside $U$. Thus, with $v=|U|$ and $m=\Pi(U)$, $$A-r-v\le |P\cap B_D|,
 \qquad
 N-r-m\le\Pi(P\cap B_D). \tag{4}$$ While the free space in $U$ has area greater than one and contains an unassigned nucleus, fill an area-one region as in Section 2 around its lexicographically first unassigned nucleus, avoiding the others. Removing these new regions leaves the space connected. They are compactly contained in $P$ and do not touch earlier cells or new cells in other patches. If the number of added regions is $\ell$, then $\ell\ge\min(m,v-1)$. Equations (4) bound the unallocated area in $P$ by $$A-r-\ell
 \le |A-N|+\Pi(P\cap B_D)+|P\cap B_D|+1.$$ All added cells have diameter at most $2\sqrt2M$.

By the same stationary transport, the unallocated area density after a stage is at most $u+d+\rho_D+b_D+\lambda$. At stage $k$ choose $h=2^k$, then choose $a$ so that $(D+2\delta)/a\le 2^{-k}$ and $\lambda\le2^{-k}$, and finally choose $M$ so $u\le2^{-k}$. Equations (1)–(3) show that this upper bound tends to zero. The unallocated sets decrease, so the final unallocated set is almost surely Lebesgue-null, by taking expectations on a countable cover by bounded squares. Sending the mass of each unit-area cell to its nucleus shows that the intensity of assigned nuclei is the covered area density, namely one. Thus almost surely no nucleus is left unassigned.

These choices are functions of $\Pi$. At each finite stage a capped patch is determined by finitely many nearby marker bisectors, and only finitely many old polygonal cells and nuclei can affect its filling. Component membership and the tests on the enumerated tiles are measurable for these finite polygonal arrangements. Coordinate comparisons and tile choices are relative to the marker. The countable-stage rule is consequently measurable and commutes with every translation. Disjoint compact cells are at positive distance from one another.

# Related Work

Krikun (Krikun 2007) obtained connected planar territories by a Riemann-map construction but did not establish boundedness. Stable Poisson allocation (Hoffman, Holroyd, and Peres 2006) gives territories that are finite unions of bounded connected pieces, rather than one connected region. Holroyd and Martin (Holroyd and Martin 2015) proved the bounded connected existence theorem with independent randomness and a diameter bound. We use their local filling idea; capped Voronoi patches and the count discrepancy estimate (3) remove the need for independently shifted nested boxes. The optimal-tail allocation of Markó and Timár (Markó and Timár 2016) and the later Poisson factor matching of Timár (Timár 2023) concern dimensions at least three. A targeted search of later work, including 2025–2026, did not locate the same planar factor construction or an earlier answer to the deterministic existence question.

# AI Usage

OpenAI Dot developed the capped-marker construction, the collar and discrepancy estimates, and the area–nucleus accounting, and drafted the proof.

# AI Reviewers

An independent OpenAI research agent checked the geometric filling, the collar and discrepancy bounds for input-dependent patches, the exhaustion argument for both area and nuclei, and measurable finite-stage dependence. The review also compared the statement with the 2014 preprint, the 2015 article, and later literature.





Hoffman, Christopher, Alexander E. Holroyd, and Yuval Peres. 2006. “A Stable Marriage of Poisson and Lebesgue.” *Annals of Probability* 34 (4): 1241–72. <https://arxiv.org/abs/math/0505668>.





Holroyd, Alexander E., and James B. Martin. 2015. “Poisson Allocations with Bounded Connected Cells.” *Electronic Communications in Probability* 20 (69): 1–8. <https://doi.org/10.1214/ECP.v20-3853>.





Krikun, Maxim. 2007. “Connected Allocation to Poisson Points in $\mathbb R^2$.” *Electronic Communications in Probability* 12: 140–45. <https://arxiv.org/abs/math/0701611>.





Markó, Roland, and Ádám Timár. 2016. “A Poisson Allocation of Optimal Tail.” *Annals of Probability* 44: 1285–99. <https://arxiv.org/abs/1103.5259>.





Timár, Ádám. 2023. “A Factor Matching of Optimal Tail Between Poisson Processes.” *Combinatorica* 43: 421–27. <https://doi.org/10.1007/s00493-023-00051-6>.




