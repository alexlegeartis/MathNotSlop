# The finite rational Beckman–Quarles problem of Zaks (2000)

**Alexey Kravatskiy**

Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).


## Original Question

A map on a subset of $\mathbb Q^d$ is unit-preserving if it sends each pair at distance $1$ to a pair at distance $1$. The finite condition $A(d)$ asks for a finite set containing each prescribed pair on which the unit distances force the distance of that pair under every map to $\mathbb Q^d$. The global condition $B(d)$ asks whether every unit-preserving map on all of $\mathbb Q^d$ is an isometry. Tyszka proved the finite statement in dimension eight; Zaks established it in additional dimensions. [Zaks, Oberwolfach 2000, Problem 6, item 2, p. 21](https://publications.mfo.de/bitstream/handle/mfo/2612/Report_00_23.pdf?isAllowed=y&sequence=1#page=21) asks:

> Are $A(d)$ and $B(d)$ true for all $d\geq 5$?

Hibi proved the global statement in all these dimensions, as reported by Zaks in 2006. We prove the finite statement in every dimension $d\geq5$.

**Theorem.** $A(d)$ holds for every $d\ge5$. The global statement $B(d)$ follows by restriction and was already known.

## Forcing $\sqrt2$ on a finite set

A distance is *finitely forced* when each rational pair with that distance has a finite witness as in the theorem. A pair is *finitely separated* when a finite witness ensures that its images are distinct. A finite construction may use any finite number of forced relations: include the corresponding witnesses and restrict the map to each.

We use two rational-geometric facts. An ordered segment can be sent to any other rational segment of the same length by a rational affine isometry: to send equal-norm $a\ne b$ to one another, reflect with normal $a-b$. Also, the squared norm on a rational subspace $W$ of dimension at least four represents any positive $r\in\mathbb Q$, by applying Meyer's theorem to the indefinite form $\|w\|^2-rz^2$ on $W\times\mathbb Q$. An isotropic nonzero vector has $z\ne0$. [Sokolov, Lemma 3](https://arxiv.org/abs/2301.06954v1).

**Lemma 1.** In dimension $d\ge5$, pairs at distance $\sqrt2$ are finitely separated.

**Proof.** Let $m$ be the largest size of a rational unit clique, $2\le m\le d+1$. Reflect a vertex $u$ of such a clique in the affine span of the other $m-1$ vertices, obtaining $u'$ by rational orthogonal projection. These two vertices are at distance $\delta=\sqrt{2+2/(m-1)}$; both are at unit distance from the $m-1$ base vertices.

Given $\|x-y\|=\sqrt2$, construct rational $z$ with $\|x-z\|=\delta$, $\|y-z\|=1$. Let $v=y-x$, $\alpha=(\|v\|^2+\delta^2-1)/(2\|v\|^2)$, and $z=x+\alpha v+w$. The strict triangle inequalities give $\delta^2-\alpha^2\|v\|^2>0$; the rational subspace $v^\perp$ has dimension at least four, so it contains a rational $w$ of that squared norm. Transfer the clique configuration to $(x,z)$ by a rational affine isometry. If $f(x)=f(y)$, then $f(x)$ and $f(z)$ are at unit distance, forming a rational clique of size $m+1$ together with the $m-1$ common unit neighbors. $\square$

**Lemma 2.** In dimension $d\ge5$, the distance $\sqrt2$ is finitely forced.

**Proof.** Use Hibi's configuration $L_d=\{(\pm e_i\pm e_j)/2:1\le i<j\le d\}$. The four points supported on any index pair form a block, with unit sides and diagonals $\sqrt2$. Blocks of disjoint support have all cross distances $1$. Adjoin the finite separation witnesses for block diagonals. We show that any map $g:L_d\to\mathbb R^d$ preserving the unit edges and not collapsing opposite corners maps every block to a square and has image of full affine dimension.

Each image block has four distinct points and affine dimension at least two, since four distinct collinear points cannot form a unit four-cycle. If a block is planar, it lies on a circle obtained by intersecting its plane with the unit sphere about a vertex of a disjoint-support block. Four distinct concyclic points forming a unit four-cycle are a square: after placing one opposite pair at $(\pm a,0)$, the other pair is $(0,\pm b)$ with $a^2+b^2=1$; concyclicity gives $a=b$. We also use that if all cross distances between two sets are equal, their direction spaces (spans of their internal differences) are perpendicular, by subtraction of four squared distance equations.

* For $d=5$, use blocks $A,B,C,D,E$ on supports $12,34,15,23,45$, respectively. Consecutive supports, including $E,A$, are disjoint. If $g(A)$ spans at least three dimensions, subtraction of squared distance equations makes its common unit locus lie in a flat of dimension at most two. Both $g(B)$ and $g(E)$ then lie on, and span the plane of, one circle in that flat. All points of $g(C)$ and $g(D)$ project orthogonally to this circle's center, since $C$ is adjacent to $B$ and $D$ to $E$. In the resulting perpendicular affine three-flat their direction subspaces are orthogonal because $C,D$ are adjacent, and each has dimension at least two. This is impossible. Any block may play the role of $A$, so every block is a square. The perpendicular direction planes of $g(A)$ and $g(B)$ give affine dimension at least four. If the whole image lay in a four-flat, the common unit locus from $g(A)$ within it would again place $g(B),g(E)$ on the same circle. Then the same argument would put $g(C),g(D)$ in a common perpendicular affine two-flat, again impossible.
* For even $d$, partition all coordinates into pairs, including the support of any designated block. For each pair $i,j$, take the two antipodal pairs through $(e_i+e_j)/2$ and $(e_i-e_j)/2$. All cross distances between the resulting $d$ antipodal pairs are $1$. Their image difference vectors $u_i$ are nonzero and orthogonal, hence a basis. Let $c_i$ denote the image midpoint of pair $i$. Subtracting squared cross distances gives $c_i-c_j\perp u_i,u_j$; for any other $k$, write $c_i-c_j=(c_i-c_k)-(c_j-c_k)$ to obtain perpendicularity to $u_k$. All midpoints coincide. From the unit cross distances $\|u_i\|^2+\|u_j\|^2=4$ for $i\ne j$, so every $u_i$ has norm $\sqrt2$. This proves the claim for any designated block and gives full dimension.
* For odd $d\ge7$, choose an arbitrary block $T$ and use the copy $K$ of $L_{d-2}$ on its complementary coordinates. Their image direction spaces are orthogonal because all cross distances are $1$. The span of $g(T)$ has dimension at least two, so the image of $K$ embeds isometrically in $\mathbb R^{d-2}$. The inductive hypothesis gives dimension $d-2$ for the image of $K$; consequently $g(T)$ spans exactly a plane and is a square. The two orthogonal direction spaces give full dimension.

Move a block diagonal by a rational affine isometry to the desired pair and carry along the finite witnesses from Lemma 1. $\square$

## Rigid integer boxes

**Lemma 3.** For $d\ge5$, the integer box $[-N,N]^d\cap\mathbb Z^d$, $N\ge2$, and each rational affine isometric copy can be enlarged by finitely many rational points so that every unit-preserving map of the enlarged set into $\mathbb Q^d$ is an affine isometry on the box.

**Proof.** First separate pairs at distance $2$: for $0,2e_1$, the point $z=(5,2,1,1,1,0,\ldots,0)/4$ has squared distances $2$ and $1$ to the endpoints, respectively. Force the first by Lemma 2 and use the unit edge for the second. Transfer by rational affine isometries as needed.

Force the diagonals of every elementary square and separate every pair of points two units apart along a coordinate axis. The complete square metric forces the parallelogram identity, so the increment in direction $i$ depends only on the coordinate level $t$, say $v_i(t)$. For distinct $i,j$, all $v_i(t)$ and $v_j(s)$ are orthogonal by the square metric. Their $d$ nonzero, pairwise orthogonal direction subspaces are therefore lines. Each increment is unit length, and consecutive signs cannot differ without collapsing a separated pair. The increments are constant in each direction and form an orthonormal basis. $\square$

**Corollary.** Every $\sqrt m$, $m$ a positive integer, is finitely forced: by Lagrange's four-square theorem a box contains $0$ and an integer vector of that length. Apply Lemma 3 and transfer to any desired rational pair.

## An arbitrary rational distance

**Proof of the theorem.** Translate to $x=0$ and suppose $y\ne0$. Put $s=\|y\|^2$ and choose an integer $R>\max\{1,s/4,(s+1)^2/(4s)\}$. Choose $d$ affinely independent rational anchors $p_1,\dots,p_d$ on the sphere $\|p\|^2=R$ in the hyperplane $p\cdot y=s/2$, and choose one more $p_{d+1}$ in the slice $p\cdot y=(s+1)/2$.

Every slice has a rational point, by applying the rational norm representation to the positive squared radius $R-\alpha^2s$ in $y^\perp$, where $p=\alpha y+w$. To obtain the full affine span in the first slice, start from one rational vector $w_0$ on the translated sphere. Choose a rational basis $v_i$ of $y^\perp$ with $w_0\cdot v_i\ne0$: take $w_0$ and its sums with a basis of its orthogonal complement in $y^\perp$. The reflections of $w_0$ in the hyperplanes of normals $v_i$ give points whose differences from $w_0$ are nonzero multiples of those basis vectors. This supplies the required anchors. The $d+1$ anchors are affinely independent, and their squared distances to $y$ are respectively $R,\ldots,R,R-1$.

For each $j$, choose a rational orthogonal $O_j$ mapping an integer vector of squared norm $R$ to $p_j$. If $M$ clears the denominators of all $O_j^\top$, then the points $0,Me_1,\ldots,Me_d$ lie in each lattice $O_j\mathbb Z^d$. Put the common points and $p_j$ in one finite box of that lattice, and apply Lemma 3 to each box. The affine isometries on the boxes agree on the common affine basis, so they are restrictions of a single isometry $I$. Include $y$ and the witnesses for its distances to the anchors, using the corollary. The squared distances from $f(y)$ and $I(y)$ to all $I(p_j)$ agree. Subtracting one distance equation from the other $d$ gives an invertible linear system; thus $f(y)=I(y)$. Since $f(0)=I(0)$ as well, the desired distance is preserved. $\square$

## Related Work

[Tyszka (2001)](https://arxiv.org/abs/math/9906001) proved the finite statement for $d=8$, even for maps into $\mathbb R^8$. [Zaks (2001)](https://doi.org/10.1007/s00022-001-8581-1) treated additional dimension families. His [2005 theorem](https://doi.org/10.1007/s00022-004-1660-3) deduces an isometry from preservation of $1$ and $\sqrt2$ when the map is defined on the whole rational space. [Zaks (2006), pp. 87–88](https://www1.mat.uniroma1.it/ricerca/rendiconti/ARCHIVIO/2006%281%29/87-94.pdf) already credits Hibi with the global statement $B(d)$ for all $d\ge5$.

Hibi's [2005 thesis](https://www.nli.org.il/en/dissertations/NNL_ALEPH990025034290205171/NLI) established the global theorem, as reported by [Zaks (2006), p. 88](https://www1.mat.uniroma1.it/ricerca/rendiconti/ARCHIVIO/2006%281%29/87-94.pdf). [Hibi (2021), Lemma 4, pp. 1941–1943](https://turcomat.org/index.php/turkbilmat/article/view/3164) gives the finite noncollapse construction using a reflected maximal unit clique, on which Lemma 1 builds. Hibi's Theorems 1*, 2*, and 3* give the finite $\sqrt2$ constructions and the dimension argument used in Lemma 2. His Theorem 3 invokes Zaks's global theorem to conclude $B(d)$. The rotated boxes and anchor argument above give an explicit passage to finite forcing for arbitrary distances. [Sokolov (2023), §4](https://arxiv.org/html/2301.06954v1#S4) treats graph isomorphisms and automorphisms rather than the arbitrary finite-domain maps in $A(d)$. The finite proof is supplied here; we make no claim of priority for the all-dimensional statement.

The failure in smaller dimensions was already known. A short obstruction: for $d\le4$, each rational unit step has coordinates in $(1/2)\mathbb Z_{(2)}$, where $\mathbb Z_{(2)}$ is the ring of rationals with odd denominator. If a common reduced denominator were divisible by $4$, reducing the sum of squared numerators modulo $4$ would force exactly four odd numerators, contrary to the same equation modulo $8$. Unit edges stay within cosets of $((1/2)\mathbb Z_{(2)})^d$. Translating just the coset of $e_1/4$ by $-e_1/4$ gives a unit-preserving map that identifies $0$ with $e_1/4$.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the finite extension argument and drafted the proof.

## AI Reviewers

A separate OpenAI Dot review checked the separation gadget, affine dimension argument, integer boxes and anchor construction. The proof is not Lean-formalized.
