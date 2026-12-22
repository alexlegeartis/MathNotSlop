# Finite-State Tail Determinism with Independent Halfspaces (2005)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Original question

A field on \(\mathbb Z^d\) is lattice-halfspace one-dependent when, for each \(i,m\), the fields on \(\{z:z_i\le m\}\) and \(\{z:z_i\ge m+2\}\) are independent. It is tail deterministic when its full field is measurable, modulo null sets, with respect to the intersection of the exterior sigma-fields over finite deletions. Bradley gave a real-valued stationary example. Burton asked:

> does there exist a nondegenerate, strictly stationary, finite-state (or even 2-state) random field
>
> [Burton's question in Bradley (2005), Question 10, p. 136](https://arxiv.org/pdf/math/0511078#page=30).

The field must have both properties above in each dimension \(d\ge2\).

**Theorem.** For every \(d\ge2\), a nondegenerate stationary field with both properties exists with at most 512 values per site. The two-state strengthening is not addressed.

## Construction in the plane

Take the triangular graph \(G\) on \(\mathbb Z^2\) with neighbor steps \(\mathcal D=\{\pm e_1,\pm e_2,\pm(e_1+e_2)\}\). For each site sample independent fair bits: the open label \(\eta_z\), the seed \(\xi_z\), and seven primitive bits \(U_{z,p}\) with \(p\in\{0\}\cup\mathcal D\). The observed vector \(X_z\) consists of \(\eta_z,\xi_z\) and seven output mask bits \(M_{z,p}\). The open labels form critical site percolation on the triangular lattice. The [annular circuit bound in Werner, §1.4](https://arxiv.org/pdf/0710.0856#page=14), and its open counterpart by color symmetry, give both colors' circuits in infinitely many independent annuli almost surely. Closed circuits imply that all open clusters are finite; open circuits yield arbitrarily large enclosing clusters.

For an open cluster \(C\), let \(N[C]\) be its closed graph neighborhood. The mask block \(P(C)\) consists of central ports \((z,0)\) at \(z\in C\) and boundary ports \((y,z-y)\) for edges \(z\in C\), \(y\notin C\). A boundary port points from a closed site to a specified open site, so belongs to just one cluster. The blocks are disjoint, and the sites carrying \(P(C)\) are exactly \(N[C]\). All labels needed to certify that \(C\) is an entire cluster are on these sites.

Write \(I(C)\) for the union of the finite graph components of \(\mathbb Z^2\setminus C\), and set \(J(C)=\{z\in I(C):\operatorname{dist}_G(z,C)\ge2\}\). The complement has one infinite component, since outside a sufficiently large box the graph is connected. Every complementary component has an edge to \(C\). If a distinct open cluster \(D\) meets a hole \(K\) of \(C\), then \(D\subset K\). All vertices outside \(K\) can reach infinity without entering \(K\), through \(C\) if needed. Thus \(D\cup I(D)\subset K\) and its hull has strictly smaller cardinality than \(C\cup I(C)\). Also \(N[D]\subset K\): an edge leaving \(K\) reaches \(C\), and distinct open clusters are not adjacent. A mask at a source site \(z\in J(C)\) is either free or owned by a cluster meeting that same hole, because the owner uses \(z\) or a neighbor and \(\operatorname{dist}_G(z,C)\ge2\).

Let \(a(C)\) be the lexicographically least member, \(q(C)=\lfloor\sqrt{|C|/9}\rfloor\), and number the nine observed bits by \(0,\ldots,8\). If \(q(C)=0\), use zero coefficients. Otherwise assign the first \(9q(C)^2\) seed bits of \(C\) in lexicographic order to triples \((r_1,r_2,b)\) with \(0\le r_1,r_2<q(C)\), \(0\le b\le8\). Define \(\kappa_C(z,b)\) by the residues of \(z-a(C)\) modulo \(q(C)\) and bit index \(b\). Copy the primitive bits at the free ports and all owned ports except the central port of \(a(C)\). Set that distinguished output so that over \(\mathbb F_2\)
\[
 \bigoplus_{p\in P(C)} M_p
 =
 \bigoplus_{\substack{z\in J(C)\\0\le b\le8}}
 \kappa_C(z,b)X_{z,b}.
\tag{1}
\]
The right side uses only fixed labels, free ports and masks with strictly smaller owner hulls. Therefore the definition is well-founded. It commutes with translations, so \(X\) is stationary. It takes at most \(2^9\) states and is nondegenerate because \(\eta_z\) is fair.

## Halfspace independence

Fix the two halfspaces \(L,R\) and let \(V=L\cup R\). Call a cluster internal to a side if its closed neighborhood is contained in that side. Because \(N[C]\) is connected and every graph edge changes each coordinate by at most one, a complete mask block on \(V\) lies entirely in one side. A check internal to a side is identified by its marker bits on that side, and its coefficients use seeds on that side. Its holes also lie on the same side, since a site past the bounding coordinate escapes along an axis ray. All nonfree source ports of an internal check are owned by other internal checks on that side, by the smaller-cluster neighborhood inclusion.

Condition on the entire collection of marker and seed bits. Take a parity character of any finite subset of masks on \(V\). Eliminate represented blocks in decreasing hull size. Conditional on smaller blocks and the free primitive bits, each block is uniform on the affine parity hyperplane (1), using independent primitive bits for all but the distinguished port. A nonempty proper subset of a block has conditional character expectation zero; a complete block is replaced by the character of the right side in (1). The latter uses only smaller owners, free ports, and fixed label factors. The elimination is finite since every replacement uses finitely many ports and strictly smaller ranks.

Whenever a complete block is used, it is internal to one side. Its replacement stays there and never touches a noninternal owner. Thus any originally represented noninternal block remains a proper subset at elimination, contributing zero, as if its observed ports were independent fair bits. When all represented blocks are internal, the same computation uses only their local rules. As finite parity characters determine the mask marginal laws, this is exactly the law obtained by using independent fair bits for all ports on \(V\) not owned by internal checks, and then imposing the internal equations. Its two sides use disjoint independent primitive bits, and each side's conditional law depends only on its own independent markers and seeds. Integrating out those labels proves independence of the full observed fields on \(L,R\).

## Recovery from the exterior

Fix a finite deleted set \(F\) and a connected box containing \(F\) and its distance-two neighborhood. Only finitely many open clusters meet that box, and all are finite. Sufficiently large enclosing open circuits belong to clusters that avoid the box, so infinitely many distinct clusters of unbounded sizes have \(F\subset J(C)\) and \(N[C]\cap F=\varnothing\). They can be found from the exterior markers by enumerating complete clusters with closed boundary whose neighborhoods avoid \(F\). Testing \(F\subset J(C)\) uses only the cluster geometry, not the erased labels.

Select such clusters with \(q(C)\) larger than both coordinate spans of \(F\). Conditional on \(\eta\), the row \((\kappa_C(z,b))_{z\in F,\,0\le b\le8}\) consists of independent fair bits, since the selected residues index distinct seeds. Distinct clusters have disjoint seed banks and the selection did not use the seeds. For each such cluster all bits on the left of (1), coefficients, and terms outside \(F\) on the right are known. The equation therefore gives an observed linear equation on the \(9|F|\) missing bits. Each unit row occurs almost surely in the infinite independent sequence and reads out its corresponding bit. This recovers the full missing field, including the open labels and seeds.

Along a finite box exhaustion, the limsup of the recovered values of a fixed binary coordinate is measurable in each exterior sigma-field (all sufficiently late terms are), hence in their raw intersection. It agrees with the coordinate almost surely, giving tail determinism.

## Higher dimensions

Use independent copies of the planar field on the slices of \(\mathbb Z^d\) with fixed last \(d-2\) coordinates. This is stationary and keeps the alphabet size. Directions one and two follow from the independent halves in each slice; for any other direction, the halfspaces use disjoint independent families of slices. A finite erasure is recovered in each affected slice. The conclusion concerns **coordinate** halfspaces, not arbitrary separated sets.

## Related Work

[Bradley (1994), Proposition 1 and Theorem 1](https://doi.org/10.1090/S0002-9939-1994-1219721-3) constructed a binary nonstationary example and a stationary example with real-valued states that encode countably many shifted copies. The nonstationary construction already uses parity checks hidden by a missing coordinate. Here the percolation geometry makes the checks and their validation translation covariant, and exterior seed bits permit recovery with a fixed finite alphabet. [Burton, Denker and Smorodinsky (1996)](https://doi.org/10.1007/BF02761036) give a finite-state bilaterally deterministic strongly mixing sequence, not a field with the halfspace independence in Question 10. Our percolation input is the classical RSW consequence stated in [Werner, §1.4, Lemma 1.2 and Corollary 1.2](https://arxiv.org/pdf/0710.0856#page=14).

## AI Usage

OpenAI Dot developed the percolation mask construction, the conditional halfspace argument, and the residue-seed reconstruction. It checked the primary formulation and the scope of the earlier constructions.

## AI Reviewers

An independent OpenAI research agent checked the mask assignment, hull ordering, halfspace marginalization, exterior reconstruction and reduction to higher dimensions.
