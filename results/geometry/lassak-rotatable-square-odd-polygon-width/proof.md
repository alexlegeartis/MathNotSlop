# Lassak (2017): sharp fixed-orientation square and improved odd-order width bounds

Status: complete proof, independently reviewed and passed by another OpenAI Dot agent on 26 December 2026. Original exact source Marek Lassak, *Approximation of convex bodies by polytopes with respect to minimal width and diameter*, Colloquium Mathematicum 149(1), 21–32, DOI 10.4064/cm6856-7-2016; received 8 Jan 2016, revised 27 May 2016, online 3 Apr 2017, arXiv:1703.10110v1 (29 Mar 2017). Primary publisher PDF https://www.impan.pl/shop/en/publication/transaction/download/product/92128#page=3 printed p23 and author preprint https://arxiv.org/pdf/1703.10110v1#page=3 (the odd-order question begins p2). Both versions explicitly ask (A) whether equilateral triangle width .5 and square width \(\sqrt{2-\sqrt3}\) of each prescribed orientation can be translated inside every width-1 planar convex body, with equilateral host worst; and (B) an improvement of \(\Lambda_{n+1}(\mathcal K^2)\ge\cos(\pi/n)\) for even n≥4, particularly n=4. The article defines \(\lambda_n(C)\) as the maximum width ratio of a contained polygon with at most n vertices, and \(\Lambda_n\) its infimum over hosts. We solve every even n in (B) with explicit quantitative improvement. For (A), the triangle guarantee is prior-implied by Steinhagen's classical inradius theorem \(r(K)\ge w(K)/3\) (triangle circumradius is 2/3 of its altitude), so do not claim new historical closure of that clause individually. The same proof below independently proves both exact sharp constants and characterizes equality hosts; the square is the substantive residual. No claim for unrestricted orientation optimum, which Eggleston had separately bounded above .536, and no new count for other conjectures in this paper.

## Related Work

Priority: latest actual MNS main README blob a13bfa1cf788aafce7db3f30851a90d3670e583c, 817240 chars, contains two existing notes on widest quadrilateral/hexagon and diameter-minimal circumscribed polygon from this exact paper, neither on these two questions. Official full LTS 92,252 solved rows 14:23:09.608231Z zero exact source/semantic, independent sibling search. ProbXiv official Lassak1 and rotated square23 (only unrelated Erdős #1071 title), no exact records/comments. EulerSolve and Luminary direct full title index, TrueTuring direct public catalogue and three untruncated subtrees (Library4747, Problems3224, D5/S3 31972 paths) zero exact. Targeted external and AI archives no later direct rotated-square or all odd-width improvement located; 1989 Gritzmann–Lassak source full indexed primary https://link.springer.com/content/pdf/10.1007/BF02187752.pdf has related width bounds, but exact-text searches for question and conjecture do not reproduce the two 2017 questions; it poses a distinct regular-pentagon extremality conjecture. Eggleston orientation-free square result distinct; full 1959 primary paper not accessed. Classical active-constraint/Carathéodory, Steinhagen, Jung and Pál diameter completion fully credited. No assertion absolute priority.

## A. Sharp prescribed orientation packing

For any compact planar convex body \(K\) of nonempty interior and fixed convex template \(T\) containing 0 in its interior, define \(s(K,T)=\max\{s\ge0:x+sT\subseteq K,\ x\in\mathbb R^2\}\). It is positive and attained (x lies in K and s bounded by diameters). Write \(h_K(u)=\max_{y\in K}y\cdot u\). At optimal pair (x,s), active set \(U=\{u\in S^1:x\cdot u+s h_T(u)=h_K(u)\}\) is nonempty compact. If 0 were outside conv U, strict separation would give d with \(d\cdot u<-\eta\) on U. By continuity, this holds with \(-\eta/2\) in a neighborhood of U, while constraints on the compact complement have uniformly positive slack. Translating x by small positive δd would make *all* constraints strictly slack, and the resulting uniform positive slack permits increasing s, since \(h_T\) is bounded. Contradiction.

Carathéodory gives a minimal subset of 2 or 3 active normals and positive weights summing to one with \(\sum\lambda_i u_i=0\). Two normals are opposite and define a containing strip S. Three minimal normals strictly positively span the plane and define a bounded containing nondegenerate triangle S (intersection of their supporting halfplanes). For any feasible translate-scale \((y,t)\) in S, summing its inequalities with weights λ and comparing them to the active equations at (x,s) gives \(t\sum\lambda_i h_T(u_i)\le s\sum\lambda_i h_T(u_i)\). The coefficient is positive because 0 is interior T. Consequently \(s(S,T)=s(K,T)\). Thus every optimal packing has an exact witness strip or triangle; this is a general reduction, no smoothness assumption.

For a strip S, \(s(S,T)=w_S/w_T(u)\), where \(w_S\) is strip width, and \(w_T(u)\) is template width perpendicular to its boundaries. Also \(w_S\ge w(K)\). If T is unit-side square, \(w_T(u)\le\sqrt2\); if T is altitude-one equilateral triangle, \(w_T(u)\le2/\sqrt3\). Both give strict bounds larger than respective conjectured constants.

For triangle S let lengths of edges be \(l_i\), outward normals \(u_i\), supporting values \(h_S(u_i)\), area A, longest edge \(D\). We have \(\sum l_i u_i=0\) (sum of oriented boundary edge vectors rotated by 90 degrees), and \(\sum l_i h_S(u_i)=2A\) (area via divergence theorem, or triangle areas after interior translation). Since three nonparallel edge normals have rank 2 and a one-dimensional null space, the affine system \(y\cdot u_i+t h_T(u_i)=h_S(u_i)\) is solvable for y when \(t=2A/\sum l_i h_T(u_i)\); weighted sum proves no larger t possible. Hence exact formula. Also \(2A=D w(S)\): the minimum width of a polygon is realized at a normal to a side (between any consecutive switching directions, the width is \(p\cdot u\) for a fixed difference of vertices p, whose second derivative in direction angle is minus its positive width, so it has no strict interior minimum). For a triangle each side-normal width is its corresponding altitude, smallest at longest side.

Take T the unit-side axis-parallel centered square. \(h_T(u)=(|u_x|+|u_y|)/2\); rotating normals to edges,
\(\sum l_i h_T(u_i)=\frac12\sum_{\partial S}(|dx|+|dy|)=w_x(S)+w_y(S)\)
(the total variation around a convex polygon in each coordinate is exactly twice its directional width). We prove for any triangle with longest side D:
\[
w_x(S)+w_y(S)\le D\sqrt{2+\sqrt3}.
\]
Choose vertex pairs attaining the horizontal and vertical ranges. If the edge is the same, their sum is at most \(\sqrt2D\). Otherwise the two selected edges share one vertex; put this vertex at 0 and vector endpoints p,q. Reflect coordinates independently so \(w_x=p_x\ge0\), \(w_y=q_y\ge0\). Their lengths and mutual distance are at most D. Let \(r=(p+q)/2,d=(p-q)/2\). Then \(|r|^2+|d|^2\le D^2\), \(|d|\le D/2\) and
\[
p_x+q_y=(1,1)\cdot r+(1,-1)\cdot d
\le\sqrt2(\sqrt{D^2-|d|^2}+|d|)
\le D(\sqrt6+\sqrt2)/2.
\]
The last scalar function is increasing for \(|d|\le D/2\). Equality holds with equilateral triangle \(p=D(\cos15^\circ,\sin15^\circ)\), \(q=D(\sin15^\circ,\cos15^\circ)\). In particular all \(D=|p|=|q|=|p-q|\) are necessary at equality.

Thus \(s(K,T)=s(S,T)\ge w(S)/\sqrt{2+\sqrt3}\ge\sqrt{2-\sqrt3}\,w(K)\), exact sharp via the displayed equilateral triangle at this relative orientation. Equality at any orientation implies triangle S equilateral and \(w(S)=w(K)\). Since K contained in equilateral S must meet each of its three unique opposite vertices to attain its minimal width in all three side-normal directions, K contains every vertex and K=S. Hence equilateral triangles are the only extremal host shapes.

For equilateral T of altitude one, \(\max h_T=2/3\), and \(\sum l_i h_T(u_i)\le(2/3)\sum l_i\le2D\). Therefore \(s(K,T)\ge w(S)/2\ge w(K)/2\). Equality occurs for equilateral S and template inverted relative to S so all three outward host normals are directed toward vertices of T. Same equality argument forces host equilateral. Steinhagen1922 already implies the existence bound directly, as noted; our proof treats both in one framework.

## B. A quantitative improvement for every odd number of vertices

Fix k≥2, \(\alpha=\pi/(2k)\), \(c=\cos\alpha\), and set
\[
 g_k=\frac{(1-c)\sin^2(\alpha/2)}{48k}>0,\quad
 d_0=1+g_k/4.
\]
Let \(c_1\) be the unique root in (c,1) of
\[
 \arccos(c_1/d_0)+(k-1)\arccos(c_1)=\pi/2.
\]
Left side is continuous strictly decreasing on [c,1], larger than \(\pi/2\) at c and strictly smaller at 1. We prove
\[
 \Lambda_{2k+1}(\mathcal K^2)\ \ge\ \min(c+g_k/2,c_1)>c.
\]
This is explicit (a monotone scalar root), no optimality claim. We also obtain a slightly stronger and simpler numerical constant for k=2 below.

### B1. Unit constant-width bodies

Normalize \(L\) to constant width 1. Write \(u(\theta)=(\cos\theta,\sin\theta)\). Each direction has a support pair of points \(p(\theta),p(\theta+\pi)\) whose difference is exactly \(u(\theta)\): their projection difference is 1 and planar diameter is 1, so equality in Cauchy–Schwarz. This also proves uniqueness of each support point (every point in its face must pair with a fixed opposite point). Its support function \(h\) is C^1 and \(p=h u+h' u'\). In distributions the curvature measure \(h+h''\) is nonnegative, and \(h(\theta)+h(\theta+\pi)=1\) implies its sum with its shifted measure is Lebesgue measure, hence it has density \(\rho\in[0,1]\) a.e. Thus \(h'\) is absolutely continuous, \(p'=\rho u'\) a.e., and \(p\) is 1-Lipschitz in the angle (including nonsmooth/non-strictly positively curved L). The directional width \(w_Q(\theta)=h_Q(u(\theta))+h_Q(-u(\theta))\) of any \(Q\subseteq L\) is also 1-Lipschitz, because it is the support function of \(Q-Q\subseteq B_2\) evaluated at u.

Choose k diametral chord directions \(\theta_i=2\alpha i\), i=0,...,k−1, and take P to be the hull of their 2k endpoints. On each projective angular gap of length \(2\alpha=\pi/k\), the maximum of the two neighboring chord projections yields width at least \(\cos(\alpha-|t|)\), where t is the signed deviation from that gap's midpoint. In particular w_P≥c everywhere. Use the first gap [0,2α]. At its midpoint \(u(\alpha)\), the projection interval of L has length 1; P's interval is contained in it and has length w≥c. One of the two extensions to the ends of L's interval is at least (1−w)/2. Add a support point z achieving that extension and set \(Q=\operatorname{conv}(P\cup\{z\})\), at most 2k+1 vertices. Its width at midpoint is at least \((1+w)/2\ge c+M\) with \(M=(1-c)/2\).

Let \(\eta=\tfrac12 M\sin(\alpha/2)>0\). On the entire closed first gap, \(w_Q\ge c+\eta\). Indeed, within angular distance M/2 of its midpoint, the 1-Lipschitz property gives \(w_Q\ge c+M/2\). Outside that distance, the two chord projections give \(w_Q\ge\cos(\alpha-M/2)\). Since \(M=(1-\cos\alpha)/2\le\alpha\), this is at least \(c+(M/2)\sin(\alpha/2)=c+\eta\) by integrating sine over [α−M/2,α].

Now redistribute the chord directions, taking \(\tau=\eta/(6k)>0\),
\[
 \theta'_0=0,\qquad
 \theta'_i=2\alpha i+(k-i)\tau,\quad i=1,\ldots,k-1,\qquad \theta'_k=\pi .
\]
The first gap increases by (k−1)τ, all remaining gaps shrink by τ. They stay positive since τ<2α. Keep z fixed and let Q′ be the hull of the 2k new chord endpoints and z. Each endpoint moved by at most (k−1)τ by the support-point Lipschitz property (also at the opposite angles). Thus \(d_H(Q,Q')\le(k-1)\tau\), so their directional widths differ by at most \(2(k-1)\tau\). On the enlarged first gap, the old Q retains width at least \(c+\eta-(k-1)\tau\) by angular Lipschitz extension past 2α. Consequently Q′ there has width≥\(c+\eta-3(k-1)\tau\ge c+\eta/2\). On every other gap, adjacent chord lengths one force width≥\(\cos(\alpha-\tau/2)\ge c+(\tau/2)\sin(\alpha/2)\), since τ≤α. The latter gain is \(\eta\sin(\alpha/2)/(12k)=M\sin^2(\alpha/2)/(24k)=g_k\), and at most η/2. Hence every unit constant-width body contains a polygon with at most 2k+1 vertices and width ≥c+g_k.

### B2. Arbitrary host, width normalized one

Let K be any planar convex body of width 1 and diameter D≥1. For D≤d_0, use the classical Pál diameter-preserving constant-width completion L⊃K of width D. Since \(h_L(u)-h_K(u)\ge0\) and its sum with the opposite discrepancy equals \(D-w_K(u)\le D-1\), we have \(d_H(K,L)\le D-1\). Scale B1 to L and get Q⊂L at most 2k+1 vertices width≥D(c+g_k). Replace each vertex of Q by a nearest point of K, retaining at most 2k+1 vertices, and take their convex hull P. Pairwise distances at most D−1 imply \(d_H(P,Q)\le D-1\) by convex combination. So
\[
 w(P)\ge D(c+g_k)-2(D-1)\ge c+g_k-2(D-1)\ge c+g_k/2.
\]

For D≥d0, choose a diameter chord of K, of length D, with direction zero. Every direction admits a parallel chord of length at least 1, because the radial function of K−K is at least 1 (all support values of K−K equal the widths of K, at least 1, so the unit disk is inside it). Set \(a_0=\arccos(c_1/d_0)\), \(a=\arccos c_1\), so \(a_0+(k-1)a=\pi/2\). On the circle of unoriented directions (length π), choose the diameter chord direction 0 and k−1 further directions so that their closed centered angular intervals of radii a0 and a, respectively, tile the circle consecutively, allowing common endpoints. This is possible by equality of the total lengths to π; diameter interval starts at −a0. For the further directions choose chords of lengths ≥1. The 2k endpoints span a polygon in K whose every directional width is at least c1: any direction angle lies within a0 of diameter chord, giving projection≥\(D\cos a_0\ge d_0\cos a_0=c_1\), or within a of another chord, giving at least \(\cos a=c_1\). Thus the claimed global bound.

### B3. Concrete simpler improvement for five vertices

For D≥26/25, choose diameter chord and any perpendicular chord of length≥1. For every unoriented angle t from diameter, the four endpoints span a polygon of width at least \(\max(D|\cos t|,|\sin t|)\), whose minimum is \(D/\sqrt{1+D^2}\ge26/\sqrt{1301}=0.720833\ldots\).

For D≤26/25, the planar Jung circumradius theorem gives a containing disk centered O of radius R≤D/√3. From width≥1 and \(h_{K-O}(-u)\le R\) follows \(h_{K-O}(u)\ge1-R\); thus the concentric disk of radius≥\(1-26/(25\sqrt3)\) is contained in K. Put a regular pentagon in this disk, with width \((1+\cos(\pi/5))(1-26/(25\sqrt3))=0.722803\ldots\). (The minimum occurs at a side normal as shown above.) Both branches are strictly greater than 18/25=0.72>1/√2, as can be checked exactly: \(26^2\cdot25^2>18^2(1301)\); for the pentagon use \(\sqrt3>433/250=1.732\) and \(\cos(\pi/5)=(1+\sqrt5)/4>809/1000\) (since \(\sqrt5>559/250=2.236\)); lower product \(1809/1000 \cdot (1-260/433)=312957/433000>18/25\). All square-root bounds follow by squaring. For the exact larger bound, the pentagon product exceeds 312957/433000, which exceeds 721/1000, and 26/√1301 is less than 721/1000 by squaring. The resulting uniform lower bound is 26/√1301; it is not claimed to be optimal.

## Preliminary related-work metadata

- Gritzmann–Lassak, *Estimates for the minimal width of polytopes inscribed in convex bodies*, Discrete Comput. Geom. 4 (1989), 627–635, DOI 10.1007/BF02187752. Existing estimates and centrally symmetric disk extremality; do not claim exact earlier open wording absent full source check.
- Steinhagen, *Über die größte Kugel in einer konvexen Punktmenge*, Abh. Math. Sem. Univ. Hamburg 1 (1922), 15–26, DOI 10.1007/BF02940577: planar r≥w/3, directly implies triangle existence. 
- Jung, *Ueber die kleinste Kugel, die eine räumliche Figur einschliesst*, J. Reine Angew. Math. 123 (1901), 241–257, DOI 10.1515/CRLL.1901.123.241: R≤D/√3 in plane.
- Pál, classical diameter-preserving completion in plane: see Martini–Montejano–Oliveros, *Bodies of Constant Width*, Birkhäuser/Springer 2019, Ch7 Theorem7.2.2, https://doi.org/10.1007/978-3-030-03868-7.
- Eggleston, orientation-free square lower bound 4−2√3 as credited by Lassak p23. This is distinct from fixed-orientation question; original full text not accessed.

AI research independently performed by assigned OpenAI Dot subagent, no human verification or Lean claim. Independent AI review passed. 

## Independent AI review

26 December 2026: An independent OpenAI Dot reviewer checked both exact primary questions and the active-normal strip/triangle reduction, weighted area formula, sharp orientation and equality, constant-width Lipschitz proof and all redistribution constants, Pál completion and long-chord coverage, and the separate five-vertex Jung estimate. Both proofs passed. The equilateral-template existence clause is prior-implied and not independently counted; no orientation-free or odd-factor optimum claim.
