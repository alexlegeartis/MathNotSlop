#### The question.

Adiprasito and Benedetti asked in their [2012 preprint, §4, Question 1](https://arxiv.org/pdf/1202.3390v1#page=11) whether every tight $d$-manifold becomes perfect after $d-2$ barycentric subdivisions (Adiprasito and Benedetti 2012). The [journal version, Question 4.5](https://doi.org/10.1016/j.ejc.2014.10.002), asks (Adiprasito and Benedetti 2015):

> Does every tight $d$-manifold in $\mathbb R^d$ become perfect after one derived subdivision? *[Adiprasito and Benedetti, Question 4.5 (2015)](https://doi.org/10.1016/j.ejc.2014.10.002)*

A subset $X$ of Euclidean space is tight if $H_*(X\cap H)\to H_*(X)$ is injective for every affine halfspace $H$. A discrete Morse function is perfect if the number of critical cells in each dimension is the corresponding Betti number. The question uses $\mathbb F_2$ coefficients in both definitions; its setting includes manifolds with boundary.

The general existence of such counterexamples is a consequence of earlier work. [Kühnel (1995), Section 3C, Lemma 3.22 and Theorems 3.23 and 3.27](https://doi.org/10.1007/BFb0096341) proves the homology decomposition for cubical power complexes (attributed there to Brehm), their tightness over every field, and tightness of full-dimensional polyhedral tubes of the same homotopy type. Applying this construction to odd torsion and using the discrete Morse inequalities over a different coefficient field gives the negative answer. The purpose here is to exhibit explicit finite complexes and a self-contained proof of their properties.



**Theorem 1**. *There is a compact connected PL $13$-manifold with boundary $M\subset\mathbb R^{13}$ that is linearly triangulable and tight over every field. No triangulation of $M$ admits an $\mathbb F_2$-perfect discrete Morse function.*



# 1. Tightness of a cubical complex

Let $K$ be a simplicial complex on $[n]$ containing every vertex. Let $Z_K$ be the subcomplex of the cube $[-1,1]^n$ that includes a cube face exactly when its set of free coordinates is a simplex of $K$. Thus $Z_K$ is the real moment-angle complex of $K$. It contains all cube edges and is connected.

Orient the interval edge $e$ from $v_-$ to $v_+$ and use the vertex basis $v_-,u=v_+-v_-$, so $\partial e=u$. For $S\subseteq[n]$ let $C_S$ be spanned by tensors with $v_-$ outside $S$, $e$ in a simplex $I$ of the induced complex $K[S]$, and $u$ in $S\setminus I$. This is an integral basis change for each fixed free-coordinate set $I$. The differential preserves $S$ and is the augmented simplicial differential of $K[S]$ with degree increased by one. For $j\ge1$ this gives $$H_j(Z_K;R) = \bigoplus_{S\subseteq[n]}\widetilde H_{j-1}(K[S];R).
 \tag{1}$$

After coordinate reflections, which preserve $Z_K$, any linear height has the form $h(x)=\sum_i w_ix_i$ with all $w_i\geq0$. Let $L_a$ be the cubical subcomplex of faces whose coordinatewise maximum vertex has height at most $a$. For an ordinary cellular basis vector with free set $I$ and fixed positive set $P$, the maximum support is $I\cup P$. A support $S$ is allowed precisely when $$-\sum_i w_i+2\sum_{i\in S}w_i\leq a.$$ Allowed supports form a down-set. Replacing fixed positives by $u+v_-$ uses only supports contained in the original maximum support. Conversely, expanding a tensor of support $S$ in the ordinary basis uses only maximum supports contained in $S$. Thus $C_*(L_a)$ consists of whole summands $C_S$ in the chain decomposition. Its inclusion into $C_*(Z_K)$ induces an injection on homology.

The natural inclusion $L_a\to Z_K\cap\{h\leq a\}$ is a homology isomorphism. Cover both spaces by their intersections with the maximal cube faces of $Z_K$. An intersection before slicing is a face $D$. The sliced intersection is convex and is nonempty exactly when the minimum corner $m_D$ has height at most $a$. In the same case $D\cap L_a$ is star-shaped about $m_D$: along the segment from a point of an allowed subface of $D$ to $m_D$, any coordinate newly becoming free was formerly fixed at $+$, so the maximum vertex never increases. Thus the two covers have the same nerve and every nonempty intersection on either side is contractible.

The homology nerve lemma is natural for these indexed covers: after common triangulation, the double complex of chains of intersections resolves the union’s chains by horizontal augmentation, and resolves the nerve by vertical augmentation (nonempty intersections are contractible). Both comparisons commute with cover inclusions. Thus $L_a\to Z_K\cap\{h\leq a\}$ is a homology isomorphism, and closed caps inject into $Z_K$. Open caps follow by direct limit.

# 2. A full-dimensional thickening

Fix $0<c<1$. Enlarge a cube face $D$ of $Z_K$ to a box $B_D$ by replacing each fixed negative coordinate by $[-1,-c]$, each fixed positive coordinate by $[c,1]$, and keeping each free coordinate in $[-1,1]$. Put $M_K=\bigcup_D B_D$. Intersections of these boxes are exactly the boxes associated to the intersected cube faces, with conflicting fixed signs giving the empty set. The coordinatewise piecewise linear map that collapses the two outer bands to the corresponding endpoints and maps $[-c,c]$ linearly to $[-1,1]$ gives a homotopy inverse to $Z_K\hookrightarrow M_K$. The straight homotopies preserve each box on $M_K$ and each cube face on $Z_K$.

The set $M_K$ is a PL manifold with boundary. At $x\in M_K$, let $A=\{i:|x_i|<c\}$ and $B=\{i:|x_i|=c\}$. Then $A\in K$. For $i\in B$ let $y_i$ be the signed local displacement positive toward $|x_i|<c$. In a sufficiently small neighborhood, the only membership condition involving these coordinates is $$A\cup\{i\in B:y_i>0\}\in K.$$ The remaining conditions are independent halfline conditions at coordinates with $x_i=\pm1$, and no conditions at the other coordinates. The allowed $B$-coordinates form the union of $\{y:y_i\leq0\text{ for }i\in B\setminus F\}$ over $F\in K$ containing $A$. This is all of $\mathbb R^B$ if one such $F$ contains $B$. Otherwise write $y=z+t\mathbf 1$ with $z\perp\mathbf 1$; the union is $$t\leq\max_{F\supseteq A,\ F\in K}\ \min_{i\in B\setminus F}(-z_i).$$ Subtracting this continuous PL bound from $t$ identifies the neighborhood with a halfspace, times the independent coordinate factors. An orthant times a Euclidean space is a PL manifold with boundary: the link of its vertex is a ball when there is a constrained coordinate. The common box grid has a finite linear triangulation. Connectedness follows from the homotopy equivalence.

For $h(x)=\sum_iw_ix_i$, $w_i\geq0$, let $W=\sum_iw_i$ and let $V_D$ be the sum of weights of coordinates that $D$ fixes at $+$. The minima on $D$ and $B_D$ are $$-W+2V_D,\qquad -W+(1+c)V_D,$$ respectively. This holds for all nonempty intersections of maximal faces and their boxes. Consequently the covers of $Z_K$ and $M_K$ by these faces and boxes have the same nerve. At height cuts related by the corresponding affine reparameterization, their capped covers also have the same nerve and the same map to the full-space nerve. Every nonempty intersection is convex. The natural nerve comparison now transports the cap injection for $Z_K$ to $M_K$. Reflections and the passage to open caps work as before. Thus $M_K$ is tight over every field.

# 3. Odd torsion forces additional critical cells

Choose $K$ with thirteen vertices: three bottom vertices $b_0,b_1,b_2$, nine top vertices $t_0,\dots,t_8$, and one cap vertex $p$. For each $i$ modulo $9$, take the triangles $$\{t_i,t_{i+1},b_{(i+1)\bmod3}\},\qquad
 \{t_i,b_{i\bmod3},b_{(i+1)\bmod3}\},\qquad
 \{p,t_i,t_{i+1}\}.$$ The first two triangles for each $i$ form a strip of the mapping cylinder of the three-fold circle cover. The last nine triangles cap its source circle by a disk. Thus $|K|$ is the degree-three mapping cone and $H_1(K;\mathbb Z)=\mathbb Z/3$.

Every edge not on the bottom circle lies in two triangles, and the graph joining triangles across those edges is connected: the strip triangles meet across their diagonals, the strips meet the cap along the top edges, and the cap triangles meet successively. Hence a mod-$2$ $2$-cycle must use either all or none of the triangles. The full sum has nonzero boundary because each bottom edge lies in three triangles. Thus $H_2(K;\mathbb F_2)=0$, and the same is true in every subcomplex of $K$, since a $2$-cycle there would also be a $2$-cycle in $K$. By the universal coefficient theorem, $H_1$ of every induced subcomplex has no $2$-torsion. Its $H_0$ and $H_2$ are free abelian.

Now take $M=M_K$. Formula (1) shows that $M$ has no integral $2$-torsion, while $H_2(M;\mathbb Z)$ has a $\mathbb Z/3$ summand from the full support. Thus $$\beta_2(M;\mathbb F_3)>\beta_2(M;\mathbb F_2).$$ Every discrete Morse function on a triangulation of $M$ has at least $\beta_2(M;\mathbb F_3)$ critical $2$-cells by the weak Morse inequalities (Forman 1998). It cannot be perfect over $\mathbb F_2$. This proves the theorem and excludes both proposed subdivision bounds.

#### A single example for all coefficient fields.

The analogous degree-$q$ cone $C_q$ has a $3q$-cycle on top and the same three bottom vertices and cap. Over any field, the nonbottom edges force every $2$-cycle to be a multiple of the coherently oriented full chain, whose boundary is $q$ times the bottom circle. All proper induced subcomplexes therefore have torsion-free homology by universal coefficients, whereas $H_1(C_q;\mathbb Z)=\mathbb Z/q$.

Set $A=C_2$ (ten vertices), $B=\Sigma^2 C_3$ (seventeen vertices), and take $M_{A\sqcup B}$. An induced subcomplex of $B$ contracts if either suspension pair contributes exactly one vertex; otherwise each full pair suspends the selected subcomplex of $C_3$. Thus only the support containing full $C_3$ and neither pair contributes $3$-torsion to $H_1$. By (1), the increases of $\beta_2$ over integral rank are $2^{17}$ in characteristic two and $2^{10}$ in characteristic three (any support in the opposite component), and zero otherwise. The characteristic-two Morse bound excludes perfection in every other characteristic. In degree four $A$ contributes no field homology; $B$ has no induced $2$-torsion, while $H_3(B;\mathbb Z)=\mathbb Z/3$. Hence $\beta_4(\mathbb F_3)>\beta_4(\mathbb F_2)$ also excludes characteristic two.

# Related Work

Both the homology decomposition (1) and the tightness and thickening results have antecedents in [Kühnel (1995), Section 3C](https://doi.org/10.1007/BFb0096341); see also [Banchoff–Kühnel (1997), Examples 2.5.5–2.5.7 and Proposition 2.6.2](https://doi.org/10.1017/9781009701815.003) and Choi–Park (Choi and Park 2017) on torsion. The height-filtration and box-thickening arguments above give a direct proof for the explicit examples. Unlike Iriye–Kishimoto (Iriye and Kishimoto 2023), we need no tightness of the link $K$. The positive three-dimensional results and convex collapsibility questions of Adiprasito–Benedetti are unaffected.

# AI Usage

OpenAI Dot independently developed the height-filtration proof, box construction and torsion argument for these examples.

# AI Reviewers

An independent OpenAI reviewer checked the source, both cap filtrations, local PL models and both coefficient obstructions. A later review identified and checked the prior work of Kühnel.





Adiprasito, Karim, and Bruno Benedetti. 2012. “Tight Complexes in 3-Space Admit Perfect Discrete Morse Functions.” <https://arxiv.org/abs/1202.3390v1>.





———. 2015. “Tight Complexes in 3-Space Admit Perfect Discrete Morse Functions.” *European Journal of Combinatorics* 45: 71–84. <https://doi.org/10.1016/j.ejc.2014.10.002>.





Choi, Suyoung, and Hanchul Park. 2017. “On the Cohomology and Their Torsion of Real Toric Objects.” *Forum Mathematicum* 29 (3): 543–53. <https://arxiv.org/abs/1311.7056>.





Forman, Robin. 1998. “Morse Theory for Cell Complexes.” *Advances in Mathematics* 134 (1): 90–145. <https://doi.org/10.1006/aima.1997.1650>.





Iriye, Kouyemon, and Daisuke Kishimoto. 2023. “Golod and Tight 3-Manifolds.” *Algebraic & Geometric Topology* 23 (5). <https://msp.org/agt/2023/23-5/agt-v23-n5-p08-p.pdf>.

Banchoff, Thomas F., and Wolfgang Kühnel. 1997. “Tight Submanifolds, Smooth and Polyhedral.” In *Tight and Taut Submanifolds*, MSRI Publications 32, 51–118. <https://doi.org/10.1017/9781009701815.003>.

Kühnel, Wolfgang. 1995. *Tight Polyhedral Submanifolds and Tight Triangulations*. Lecture Notes in Mathematics 1612. Springer. <https://doi.org/10.1007/BFb0096341>.
