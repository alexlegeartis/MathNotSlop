# Saturated Diagonals of Compact Equivariant CW Complexes (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $G$ be a compact Lie group and $X$ a compact $G$-CW complex. For every $r\ge2$, the inclusion of the orbit fiber product $X\times_{X/G}\cdots\times_{X/G}X$ in $X^r$ is a closed $G^r$-cofibration. The proof attaches relative product cells to the orbit fiber product, using that the common-orbit condition within a product of open cells is either empty or the ordinary diagonal of their disk coordinates. It does not require compatible triangulations of the attaching maps. For $r=2$, this resolves an open problem of Lubawski and Marzantowicz and establishes the applicability of their Whitehead-type definition of invariant topological complexity on every compact $G$-CW complex.

## 1. Original question

Wojciech Lubawski and Wacław Marzantowicz state the problem in [*A new approach to the equivariant topological complexity*, arXiv:1303.0171v1 (2013), Open Problem 3.21, pp. 18–19](https://arxiv.org/pdf/1303.0171v1#page=18), and as [Open Problem 3.17 in v3 (2014), p. 14](https://arxiv.org/pdf/1303.0171v3#page=14). The journal version is [*Invariant topological complexity*, Bull. London Math. Soc. 47 (2015), 101–117](https://doi.org/10.1112/blms/bdu090). In the following question, $A_2(X)=\{(x,y)\in X^2:Gx=Gy\}$ denotes their saturated diagonal.

> Is it true that $A_2(X)\subseteq X\times X$ is always a closed $G\times G$-cofibration for a compact $G$-CW complex $X$ and a compact Lie group $G$?

Their finite-group ANR argument does not automatically extend to infinitely many translated diagonals. [Grant's 2024 survey](https://arxiv.org/pdf/2402.01540v1#page=10) explicitly identifies the compact-Lie cofibration question as open following Theorem 4.9. Its geometric importance is that the saturated diagonal replaces the ordinary diagonal in the Whitehead-type characterization of invariant topological complexity.

## 2. Theorem

Let $G$ be a compact Lie group and $X$ a compact Hausdorff $G$-CW complex. For an integer $r\ge2$, let
$$
 A=A_r(X)=\{(x_1,\ldots,x_r)\in X^r:Gx_1=\cdots=Gx_r\}
       =X\times_{X/G}\cdots\times_{X/G}X .
$$
Equip $X^r$ with the componentwise action of $K=G^r$. Then $A\hookrightarrow X^r$ is a closed $K$-cofibration. In fact, $A$ is itself a finite $K$-CW complex with one equivariant cell for each equivariant cell of $X$. If the cell of $X$ is $G/H_e\times \operatorname{int} D^{p_e}$, the corresponding cell of $A$ is $K/H_e^r\times \operatorname{int}D^{p_e}$.

An inclusion is a $K$-cofibration here exactly in the equivariant homotopy extension sense: for every $K$-space $Z$, a $K$-map on the larger space and a $K$-homotopy on the smaller one starting at its restriction have a $K$-homotopy extension. The time interval has trivial action. Closedness is included. This is the ordinary equivariant cofibration, not a stronger unstated requirement of a smooth neighborhood.

### Proof

### Finiteness and closedness We use the usual $G$-CW structure: for each equivariant cell $e$ there is a characteristic map
$$
 \chi_e:G/H_e\times D^{p_e}\longrightarrow X
$$
which is an equivariant homeomorphism on $G/H_e\times\operatorname{int}D^{p_e}$ onto its open equivariant cell and sends its boundary into the $(p_e-1)$-skeleton of $X$. The open cells partition $X$; the equivariant skeleta are obtained by pushouts.

Passing to orbits gives the ordinary CW complex $X/G$: the orbit of each $G/H_e\times D^{p_e}$ is $D^{p_e}$, with the induced boundary attaching map. The orbit construction preserves the attaching pushouts and the final topology because it is quotient by the equivalence relation of the group action (equivalently, it is left adjoint to putting a trivial action on a space). Thus there is exactly one ordinary cell per equivariant cell. The compactness of $X$ implies compactness of $X/G$; a compact ordinary CW complex has finitely many cells. Recall the usual proof: if infinitely many open cells met a compact subset, choose a point in each of countably many different open cells. The closure-finite property and weak topology imply every subset of these chosen points is closed (it meets a closed cell in only finitely many chosen points), giving an infinite closed discrete subset of the compact subset. In particular $X/G$, and hence $X$ in the equivariant sense, has only finitely many cells. The empty complex causes no difficulty, so assume $X\ne\varnothing$.

The map
$$
 X\times G^{r-1}\longrightarrow X^r,\qquad
 (x,g_2,\ldots,g_r)\longmapsto (x,g_2x,\ldots,g_rx)
$$
has image $A$. Its domain is compact and its target is Hausdorff, so $A$ is compact and closed. It is $K$-invariant by its definition.

### A relative pair on each product cell For an ordered tuple of equivariant cell labels $\mathbf e=(e_1,\ldots,e_r)$, put
$$
 O_{\mathbf e}=\prod_{i=1}^{r}G/H_{e_i}
       \cong K/\prod_{i=1}^r H_{e_i},\qquad
 B_{\mathbf e}=\prod_{i=1}^r D^{p_{e_i}},\qquad
 d(\mathbf e)=\sum_i p_{e_i}.
$$
The product characteristic map $\Phi_{\mathbf e}:O_{\mathbf e}\times B_{\mathbf e}\to X^r$ is the product of the $\chi_{e_i}$. It is equivariant, its restriction to $O_{\mathbf e}\times\operatorname{int} B_{\mathbf e}$ is a homeomorphism onto the corresponding product of open cells, and the interiors of distinct blocks are disjoint. The boundary $\partial B_{\mathbf e}$ consists of the union of products with at least one disk coordinate on its boundary (with $\partial D^0=\varnothing$). Consequently every boundary point maps into a product of open cells of strictly smaller total disk dimension.

What is the preimage of $A$ among interior points? Each open equivariant cell is invariant and distinct from all other open equivariant cells. Within $G/H_e\times\operatorname{int}D^{p_e}$, the $G$-orbits are exactly $G/H_e\times\{u\}$. Thus the preimage is empty on the interior unless all $e_i$ coincide as cell labels, not just as orbit types. If they all coincide with a label $e$, the preimage is precisely
$$
 O_{\mathbf e}\times\{(u,\ldots,u):u\in\operatorname{int}D^{p_e}\}.
$$
This description does not involve the attaching maps on the boundary.

Define the closed subset
$$
 C_{\mathbf e}=
 \begin{cases}
  \partial B_{\mathbf e},&\text{if the labels are not all identical},\\
  \partial B_{\mathbf e}\ \cup\
       \{(u,\ldots,u):u\in D^{p_e}\},&\text{if }e_1=\cdots=e_r=e .
 \end{cases}
$$
The key claim is that $C_{\mathbf e}\hookrightarrow B_{\mathbf e}$ is an ordinary closed cofibration. To see it concretely, take homeomorphisms of the closed disks with closed cubes, preserving their boundaries, and use the same homeomorphism in each occurrence of a repeated label. Thus $B_{\mathbf e}$ is a cube of dimension $d(\mathbf e)$. In the case of identical labels, the diagonal is cut out by the linear equations $u_{i,j}=u_{k,j}$ for all disk-coordinate indices $j$ and copies $i,k$. Cut the cube by this finite set of hyperplanes; the resulting finite polyhedral subdivision has both its boundary and the diagonal as unions of faces. Taking the barycentric subdivision yields a finite simplicial complex in which their union is a subcomplex. In the case of nonidentical labels, just triangulate the cube respecting its boundary. Hence the claim follows from the homotopy extension property for a simplicial pair. The zero-dimensional cases are also simplicial pairs: either $C_{\mathbf e}=\varnothing$ or $C_{\mathbf e}=B_{\mathbf e}$.

The inclusion
$$
 O_{\mathbf e}\times C_{\mathbf e}
 \ \hookrightarrow\
 O_{\mathbf e}\times B_{\mathbf e}
\tag{1}
$$
is therefore a $K$-cofibration. Indeed, the ordinary homotopy extension property gives a retraction of $B_{\mathbf e}\times I$ onto $B_{\mathbf e}\times\{0\}\cup C_{\mathbf e}\times I$, by applying it to the identity map into this union. Take its product with the identity on $O_{\mathbf e}$. Since $K$ acts only on the latter factor, the resulting retraction is $K$-equivariant. This gives the equivariant homotopy extension property for (1) with arbitrary $K$-space target.

### Assemble the relative pairs over the saturated diagonal Set $Y_{-1}=A$, and for each integer $n\ge0$, let
$$
 Y_n=A\cup\bigcup_{d(\mathbf e)\le n}
              \Phi_{\mathbf e}(O_{\mathbf e}\times B_{\mathbf e})
     \ \subseteq X^r .
$$
All these sets are finite unions of compact invariant subsets and hence compact Hausdorff in their induced topologies. They exhaust $X^r$ after finitely many steps.

For a tuple with $d(\mathbf e)=n$, the exact preimage of $Y_{n-1}$ under $\Phi_{\mathbf e}$ is $O_{\mathbf e}\times C_{\mathbf e}$. In fact, all boundary points map into products of smaller total dimension, so lie in $Y_{n-1}$. An interior point belongs to no image of a block of smaller total dimension, since every point of such an image lies in a product of open cells whose coordinate dimensions are at most the dimensions of that block. For interior points, therefore, membership in $Y_{n-1}$ reduces to membership in $A$, which was characterized in (b).

Consider the diagram of compact spaces
$$
 \begin{array}{ccc}
 \coprod_{d(\mathbf e)=n} O_{\mathbf e}\times C_{\mathbf e}
      &\longrightarrow&Y_{n-1}\\
 \downarrow &&\downarrow\\
 \coprod_{d(\mathbf e)=n} O_{\mathbf e}\times B_{\mathbf e}
      &\longrightarrow&Y_n .
 \end{array}
$$
The horizontal maps on the coproducts are induced by the characteristic maps. It is a pushout, with the subspace topology shown: the map from the pushout to $Y_n$ is continuous and surjective by definition. It is injective because every point of each product block outside its relative subspace maps injectively to its own open product cell outside $A$, all these open product cells are disjoint, and the preimage of $Y_{n-1}$ is exactly the relative subspace. This accounts for every identification, including characteristic maps that make arbitrary identifications on the boundary. Since the pushout is compact and $Y_n$ is Hausdorff, this continuous bijection is a homeomorphism. It is equivariant, as are all maps in the diagram.

For completeness, one need not invoke any equivariant model-category convention to obtain the HEP at this step. Suppose a $K$-map $F:Y_n\to Z$ and a $K$-homotopy $h:Y_{n-1}\times I\to Z$ starting at $F|_{Y_{n-1}}$ are given. Pull them back to every block and to the relative subspace (1). Extend the pulled-back homotopy by (1). Together with $h$ these extensions agree on all identifications in the displayed pushout, so they descend to a $K$-equivariant map $Y_n\times I\to Z$. Continuity follows from the quotient topology: the surjection from the finite disjoint union of $Y_{n-1}$ and the compact blocks onto $Y_n$, multiplied by $I$, is still a continuous surjection from a compact space to a Hausdorff space and hence a quotient map. The descended homotopy starts at $F$ and extends $h$.

Thus each closed inclusion $Y_{n-1}\hookrightarrow Y_n$ has the equivariant homotopy extension property. A finite composition has that property by successive extension. Since $Y_{-1}=A$ and $Y_n=X^r$ eventually, $A\hookrightarrow X^r$ is a closed $K$-cofibration as asserted.

This is a finite filtration by equivariant cofibration attachments. We have not assumed that the original product CW structure already makes the diagonal a subcomplex, nor that subdivisions on different characteristic-disk boundaries agree. Those would be unjustified claims for arbitrary attaching maps. Our construction avoids that compatibility issue by preattaching the entire saturated diagonal and all strictly lower-dimensional product cells.

### The finite equivariant CW structure on the saturated diagonal itself For each $e$, consider the equivariant characteristic map
$$
 (G/H_e)^r\times D^{p_e}\longrightarrow A,\qquad
 ((z_i)_{i=1}^r,u)\longmapsto
     (\chi_e(z_1,u),\ldots,\chi_e(z_r,u)).
$$
Its image is in $A$ because all $(z_i,u)$ lie in the same $G$-orbit in the domain of $\chi_e$. Its interior is a homeomorphism onto the saturated-diagonal portion of the product of $r$ copies of the open cell $e$. These interiors are pairwise disjoint and fill $A$. Its boundary maps into $A\cap (X^{(p_e-1)})^r$, where $X^{(j)}$ denotes the $j$-skeleton, again by equivariance and the attaching-map property. Attach these finitely many blocks in order of $p_e$, taking the ordinary boundary as the relative subspace. At each step the same compact-to-Hausdorff pushout argument as in (c) verifies the topology. This is a genuine $K$-CW structure with equivariant cells $K/H_e^r\times\operatorname{int}D^{p_e}$. For finite $G$ and $r=2$, this cell structure is already present in Słomińska (1991), p. 11, while the relative inclusion argument applies to arbitrary compact Lie groups. $\square$

## 3. Consequence for the original invariant complexity

For $r=2$, $A_2(X)=\daleth(X)$ is precisely the saturated diagonal of Lubawski–Marzantowicz. The theorem supplies the hypothesis in their Corollary 3.12 (preprint v3, p. 13), and the corresponding Theorem 2.7 on the Whitehead version. In their unreduced convention this yields
$$
 TC^G(X)={}^{A_2(X)}\operatorname{cat}_{G\times G}(X^2)
  ={}^{A_2(X)}\operatorname{cat}^{Wh}_{G\times G}(X^2).
$$
Here the first relative category is defined by invariant open covers whose members equivariantly compress into $A_2(X)$; the Whitehead version is defined by factoring a diagonal, up to equivariant homotopy, through the relative fat wedge, i.e. the set of tuples with at least one coordinate in $A_2(X)$. These are the source's definitions and equality; the new ingredient is the verified cofibration for every compact $G$-CW complex.

One can check that the source's category argument applies directly on our compact spaces without any implicit ANR extension. More generally let $Y$ be compact Hausdorff with a compact group $K$ acting, and let $A\subseteq Y$ be a closed invariant $K$-cofibration. By HEP there is a $K$-retraction $Y\times I\to Y\times\{0\}\cup A\times I$. The set $N$ of points of $Y$ whose image at time 1 has positive time coordinate is an invariant open neighborhood of $A$; the first coordinate of the retraction gives a $K$-compression of $N$ into $A$. If the diagonal is equivariantly homotopic to a map into a relative fat wedge, the inverse images of $N$ under the endpoint coordinate maps give the desired invariant open cover. Conversely, for a finite such open cover, shrink it in the compact Hausdorff orbit space $Y/K$ to invariant closed subsets still covering $Y$. Choose invariant continuous cutoff functions equal to 1 on the shrunken sets and with support in the corresponding open sets, by normality of that orbit space. Use each cutoff to stop its compression at time zero outside the open set. This gives global equivariant homotopies from the identity on $Y$ whose endpoint product maps into the fat wedge. Hence the category equality follows, and the source's identification with invariant topological complexity gives the displayed formula.

For arbitrary $r$, the same cofibration hypothesis in the sequential invariant complexity of Bayeh–Sarkar is available without their finite-group or restricted compact-abelian-group assumptions, provided $X$ is compact $G$-CW. This is a consequence of the same theorem. No product inequality is claimed new: the 2026 paper of Arora–Daundkar gives a separate, more general method that removes this particular hypothesis from the product inequality.

## 4. Related work

- [Słomińska (1991), *Hecke structure on Bredon cohomology*, Fund. Math. 140, 1–30](https://doi.org/10.4064/fm-140-1-1-30), p. 11, already describes the orbit fiber product's natural $G\times G$-CW structure for finite groups.
- [Lubawski–Marzantowicz (2015)](https://doi.org/10.1112/blms/bdu090), Theorem 3.15, treats finite $G$ acting on compact $G$-ANRs, with a different and more general hypothesis on $X$. Their Theorem 2.7 and Corollary 3.12 already give the category comparison conditional on a closed cofibration.
- [Bayeh–Sarkar (2020), *Higher equivariant and invariant topological complexities*](https://doi.org/10.1007/s40062-020-00260-6), [preprint](https://arxiv.org/pdf/1804.08006#page=11) Theorem 4.11 and Corollary 4.12 give a higher-arity cofibration for finite groups and a restricted compact abelian case. The present proof covers arbitrary compact Lie groups and compact equivariant CW complexes.
- [Pflaum–Wilkin (2019), *Equivariant control data and neighborhood deformation retractions*](https://doi.org/10.4310/MAA.2019.v26.n1.a2), [preprint](https://arxiv.org/abs/1706.09539), prove equivariant cofibration for a closed invariant union of strata in a suitable Whitney (B)-regular stratification. Here no such additional ambient structure or compatible triangulation of attaching maps is assumed.
- [Błaszczyk–Espinosa Baro–Viruel (2025), *On properties of effective topological complexity and effective Lusternik–Schnirelmann category*](https://doi.org/10.1017/prm.2024.112), [preprint](https://arxiv.org/pdf/2402.18524v2#page=26) §7, use the finite-group ANR result for cohomological nonvanishing.
- [Grant (2024), *Equivariant topological complexities*](https://doi.org/10.4171/ESIAM/4/6), [preprint](https://arxiv.org/pdf/2402.01540v1#page=10) after Theorem 4.9, explicitly identifies the compact-Lie question as open.
- [Arora–Daundkar (2026), *Equivariant and invariant parametrized topological complexity*](https://doi.org/10.1017/prm.2026.10147), [preprint v5](https://arxiv.org/pdf/2412.12921v5#page=24) Theorem 4.17 and Corollary 4.18, establish a more general product inequality without the saturated-diagonal cofibration hypothesis. No new product inequality is asserted here. The theorem concerns compact $G$-CW complexes, not arbitrary compact $G$-ANRs.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the complete equivariant homotopy extension argument and relevant prior work.
