# The question

In the hole problem, a polygonal disk $P$ has a prescribed boundary map $f:\partial P\to\mathbb R^d$, and one seeks an isometric filling. Here isometric means preserving path lengths, not preserving all ambient distances. Demaine and Ku credit the general problem to Barry Hayes (2001). Their 2014 preprint, published in the 2015 *Origami${}^6$* proceedings, explicitly includes $d=3$ and proves that a filling exists if $f$ is nonexpansive and maps edges to congruent segments (Demaine and Ku 2015, secs. 1, 3 and 7). This theorem allows self-intersections. Section 9 leaves open whether one can “construct non-self-intersecting solutions by directing the algorithm’s decisions appropriately through the solution space,” noting the flexibility of generic inputs. The authors return to related multi-state crease patterns in (Demaine and Ku 2017), again distinguishing isometric existence from nonintersection.



**Theorem 1**. *There is a valid boundary map of a regular octagon into $\mathbb R^3$ whose image is an unknot, but for which every isometric filling has a transverse self-intersection. This holds even if the filling is required only to have the prescribed boundary *image*. In a relatively open neighborhood of a nearby valid boundary map, every nonadjacent vertex pair strictly contracts and no such filling is a uniform limit of embeddings.*



# The octagon and its boundary

Take the paper vertices in order on the unit circle at angles $j\pi/4$. Write $$\begin{gathered}\alpha=1/\sqrt2,\qquad \varepsilon=1/10,\qquad L=\sqrt{2-\sqrt2},\\
  h=\sqrt{L^2-\alpha^2},\qquad
  k=\sqrt{L^2-(1+\varepsilon^2)/4}.\end{gathered}$$ In order, their images are $a,p,b,r,c,q,d,s$, where $$\begin{aligned}
 a&=(-\alpha,0,0),& p&=(0,0,h),&
 b&=(\alpha,0,0),\\
 c&=(0,\alpha,\varepsilon),& q&=(0,0,h+\varepsilon),&
 d&=(0,-\alpha,\varepsilon),\\
 r&=(\alpha/2,\alpha/2,\varepsilon/2)+
       \frac{k}{\sqrt{1+\varepsilon^2}}(\alpha\varepsilon,-\alpha\varepsilon,1),
 &s&=(-r_x,-r_y,r_z).
\end{aligned}$$ Interpolate linearly on the eight edges. The vector used to offset $r$ from the midpoint of $bc$ is perpendicular to $c-b$ and has length $k$. Hence $br$ and $rc$ both have length $L$, as do their half-turn images $as,sd$. The other four edges have length $L$ by the definition of $h$.

The smaller cyclic gap between nonadjacent vertices is $2$, $3$, or $4$. The source distances are respectively $\sqrt2$, $\sqrt{2+\sqrt2}>1.8$, and $2$. At gap $2$, the two bases $ab,cd$ have length $\sqrt2$; the other even-index pairs $bc,da$ have length $\sqrt{1+\varepsilon^2}<\sqrt2$. Each odd-index pair at gap $2$ is one of $pr,rq,qs,sp$. Its squared horizontal displacement is less than $1/4+0.06^2$, and its vertical displacement is less than $0.65$, because $k<0.6$ and $0.1<h<0.32$. Thus its squared distance is less than $0.6761<2$. The same horizontal-plus-vertical bound gives $|r|,|s|<0.83$, and the other six vertices have norm less than $0.83$ directly. Target distances at gaps $3$ and $4$ are therefore less than $1.66$. These constants follow, for example, from $7/5<\sqrt2<10/7$.

The vertex inequalities imply nonexpansion on the whole boundary (Demaine and Ku 2015, Lemma 3). Indeed, write points $x,y$ of two edges as the means of independent random endpoints $X,Y$. Then $$|x-y|^2=\mathbb E|X-Y|^2-\operatorname{Var}(X)-\operatorname{Var}(Y).$$ On the target edges the same variance terms are subtracted, since edge lengths are unchanged. Comparing the expectations proves the claim.

<figure>

<figcaption>The two disjoint paper triangles are shaded. In projection, <em>p</em> and <em>q</em> coincide at the crossing, with <em>q</em> above <em>p</em>.</figcaption>
</figure>

In the $xy$-projection, the two axial chains $apb,cqd$ cross at the origin. Their respective heights there are $h,h+\varepsilon$. The connecting chains $brc,dsa$ project to the straight corner cuts in the first and third quadrants, with $r,s$ strictly between their respective endpoints. Thus the spatial polygon is embedded and the projection has just one crossing. A small generic tilt can move the crossing off the vertices without changing the diagram: near the crossing each strand remains a graph of slope less than one over its original axis, while no other distinct strands meet. Removing the single curl by Reidemeister I shows that this boundary is an unknot.

# Two forced triangles

A path-length-preserving map $g$ on the convex paper is Euclidean nonexpansive: apply length preservation to a straight chord. We first allow the literal source condition $g(\partial P)=
f(\partial P)$. A surjective nonexpansive boundary map onto our simple target curve has target arclength variation at most the perimeter $8L$. In arclength coordinates a degree-zero circle-map lift must have range at least $8L$, hence variation at least $16L$; degree of magnitude at least two also takes at least $16L$. Degree $\pm1$ thus forces equality of variation and total displacement. The lift is monotone and 1-Lipschitz in arclength, so it is unit speed up to orientation. The arclength Lipschitz property follows by taking lengths along boundary subarcs. Every source corner maps to a target corner: otherwise two points at arclength $\eta$ on either side would map $2\eta$ apart, exceeding their source chord $2\eta\sin(3\pi/8)$. All eight target vertices are genuine spatial turns. Thus the prescribed image identifies vertices up to cyclic shift and reversal. In what follows the material triangles are labeled using that identification.

For $x=\sum_i\lambda_i v_i$ in a material triangle, let $y=\sum_i\lambda_i g(v_i)$ and use nonexpansion to obtain $$|g(x)-y|^2\le
 \sum_{i<j}\lambda_i\lambda_j
       \bigl(|v_i-v_j|^2-|g(v_i)-g(v_j)|^2\bigr).
 \label{eq:slack}$$ This is the weighted variance identity applied on source and target. When all three vertex distances agree, the triangle is forced to be the affine isometry to its three target vertices.

The disjoint material triangles with target triples $a,p,b$ and $c,q,d$ satisfy this condition. Their target triangles $T_1,T_2$ lie in $y=0$ and $x=0$, respectively. Every point $(0,0,z)$, $\varepsilon<z<h$, is interior to both. This is a transverse crossing of disjoint portions of paper.

In addition, their target boundary loops are disjoint and have linking number of magnitude one. The edge $cd$ meets $T_1$ once transversely, at $(0,0,\varepsilon)$; the other edges of $\partial T_2$ meet its plane only at $q$, above $T_1$. Linking number is stable under sufficiently small uniform perturbations of this pair of disjoint loops. But any embedded disk sends the first material triangle to a spanning disk disjoint from the second material loop, which makes the linking number zero. Hence no filling is even a uniform limit of embeddings.

# Strict and open obstructions

The obstruction does not rely on exact equality at the bases. Replace the four axial endpoints by the same formulas with $\beta=(1-10^{-6})\alpha$ in place of $\alpha$, keeping $L$ and $\varepsilon$ fixed. Set $h_\beta=\sqrt{L^2-\beta^2}$. Again take $r$ at the midpoint of the new $bc$, offset by $k_\beta=\sqrt{L^2-(2\beta^2+\varepsilon^2)/4}$ along the normalized projection of $e_z$ to $(c-b)^\perp$, and use the same half-turn for $s$. All edges still have length $L$. Here $0.7<\beta<\alpha$, $h_\beta<0.34$, $k_\beta<0.6$. The connector apices have squared horizontal norm less than $1/4+0.061^2$, since their midpoint and horizontal offset are perpendicular and the offset has norm $k_\beta\varepsilon/\sqrt{2\beta^2+\varepsilon^2}<0.061$. The vertical bound $0.65$ is unchanged. The earlier estimates therefore still hold, except that the bases now strictly contract too. The projected picture remains the same type.

For the original linked curves their separation is greater than $0.05$. At any $(x,0,z)\in\partial T_1$, the height $z$ is within $(h/\alpha)|x|$ of one of $0,h$; for $(0,y,z')\in\partial T_2$ it is within $(h/\alpha)|y|$ of one of $\varepsilon,h+\varepsilon$. The two sets of levels are separated by $\varepsilon=0.1$, and $h/\alpha<1/2$, so the distance between the two points exceeds $0.05$.

In the perturbed data, the six triangle vertices move by less than $2\cdot10^{-6}$, since $$h_\beta-h=(\alpha^2-\beta^2)/(h_\beta+h).$$ For every nonexpansive filling, <a href="#eq:slack" data-reference-type="eqref" data-reference="eq:slack">[eq:slack]</a> bounds the square of the deviation from affine interpolation by $(2-4\beta^2)/4<10^{-6}$: the only changed slack in each triangle is its base, and the product of its two barycentric weights is at most $1/4$. Hence each material loop is sent within $0.002$ of its original linked curve, where the same nonzero linking number persists. An embedded filling, or a limit of embedded fillings, is again impossible.

The estimates have strict margins, and the boundary is an embedded polygon with eight genuine turns. They survive small perturbations of all eight target vertices relative to the equal-edge-length constraints; all nonadjacent pairs still contract, and the bound <a href="#eq:slack" data-reference-type="eqref" data-reference="eq:slack">[eq:slack]</a> varies continuously. The boundary is still unknotted by the resulting small polygonal isotopy. Thus nonintersection is not even a dense property of valid inputs in this fixed-octagon model. This does not classify the feasible inputs, or answer the different planar problem of assigning layers to a planar boundary map.

# AI Usage

OpenAI Dot developed the linked-triangle obstruction, the octagon coordinates and strict perturbation, and drafted the proof after checking the original and related literature.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, exact boundary geometry, forced crossings and linking obstruction.





Demaine, Erik D., and Jason S. Ku. 2015. “Filling a Hole in a Crease Pattern: Isometric Mapping from Prescribed Boundary Folding.” In *Origami 6, Volume 1: Mathematics*, 177–88. American Mathematical Society. <https://erikdemaine.org/papers/HoleFilling_Origami6/paper.pdf>.





———. 2017. “Folded Structures Satisfying Multiple Conditions.” *Journal of Information Processing* 25: 601–9. <https://doi.org/10.2197/ipsjjip.25.601>.




