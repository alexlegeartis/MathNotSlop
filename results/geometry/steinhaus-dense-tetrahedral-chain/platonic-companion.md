# Dense face-reflection chains of the Platonic solids (Stewart, 2019)

Companion to *Steinhaus’s dense tetrahedral chain (1956)*, for independent review. The exact source is Ian Stewart, [*Tetrahedral chains and a curious semigroup*, Extracta Math. 34 (2019), p. 100](https://revista-em.unex.es/index.php/EM/article/download/2605-5686.34.1.99/69/223#page=2), immediately after the statement of Steinhaus P 175(2). Stewart says that the density analogue for cubes is false and proposes the analogue for the other regular solids. This is the density question, not the existence or nonexistence of closed chains. Searches for the exact Platonic comparison and the full affine group in recent preprints, Hexagon, MathNotSlop, and author literature found no direct match; no priority claim. Nonconsecutive members can overlap.

**Theorem.** Among the five Platonic solids, precisely the non-cubes admit a chain of congruent labeled copies, with each step a reflection in an actual face of the preceding copy, whose labeled placements are dense along every tail. The chains can be chosen with no repeated supporting mirror plane and no repeated unlabelled placement. For each noncube, four actual face reflections suffice for the dense isometry subgroup.

## 1. The common argument for passing to one chain

Work with four nonparallel labeled faces of a polyhedron \(P\) and write \(s_i\) for reflection in their supporting planes. Suppose their group \(G\) is dense in \(E(3)\), every product \(s_i s_j\) for distinct \(i,j\) has positive powers approaching identity, and no nonempty reduced word of the four letters stabilizes \(P\) setwise. Reduced means no consecutive equal letters. The latter condition also ensures that distinct reduced words act differently, by cancellation.

For a reduced prefix \(w\) and a nonempty target open \(U\), choose a reduced nonempty word \(v\) with \(g_wg_v\in U\). Pick \(a\) unlike the last letter of \(w\) if it exists, and \(b\) unlike \(a\) and the first letter of \(v\). A sufficiently near-identity \((s_as_b)^m\) gives a reduced extension \(w(ab)^mv\) ending in \(U\). Repeat for a countable basis, visiting each element infinitely often. In a placement \(gP\), reflecting in the physical facet \(gF_i\) gives \(g s_i(P)\); since \(F_i\) is supporting, the interiors of these two copies lie on opposite sides and their intersection is just \(gF_i\). If the same supporting plane were used at two steps \(k<j\), then their reflections would coincide. Canceling the initial placement conjugacies would give \(s_{i_{k+1}}=u s_{i_{j+1}}u^{-1}\) with reduced \(u=s_{i_{k+1}}\cdots s_{i_j}\) and \(i_j\ne i_{j+1}\), a contradiction because the right side is strictly longer and reduced. Repetition of \(P\) would make a nonempty reduced suffix stabilize it. This proves all the desired chain properties once the group conditions hold.

A general modular test used below: work over a ring \(A\subset\mathbb R\) with maximal ideal \(\mathfrak p\) and a nonzero multiplier \(q\in\mathfrak p\). If \(qR_i\), where \(R_i\) is the linear part of \(s_i\), is in \(M_3(A)\) and reduces to a nonzero scalar multiple of \(n_i n_i^{\mathsf T}\) in \(A/\mathfrak p\), with all \(n_i\ne0\) and \(n_i\cdot n_j\ne0\) modulo \(\mathfrak p\) for \(i\ne j\), then a scaled product of \(\ell>0\) reduced letters is nonzero modulo \(\mathfrak p\). It is a nonzero scalar multiple of \(n_{i_1}n_{i_\ell}^{\mathsf T}\), by multiplying the rank-one operators. Therefore the unscaled reduced product's linear part is not in \(M_3(A)\). In each case we explicitly check that symmetries of \(P\) do have matrices in \(M_3(A)\).

## 2. Tetrahedron, octahedron and icosahedron

The tetrahedron is the main Steinhaus theorem. In the octahedron and icosahedron choose the four outward face normals
\[
(1,1,1),\ (1,-1,-1),\ (-1,1,-1),\ (-1,-1,1).
\]
They have norm squared \(3\) and mutual inner product \(-1\). For the octahedron \(\operatorname{conv}\{\pm e_1,\pm e_2,\pm e_3\}\) the supporting planes are \(n\cdot x=1\).

For the icosahedron put \(\phi=(1+\sqrt5)/2\) and use its standard vertex set
\[
\mathcal N=\{(0,s,t\phi),(s,t\phi,0),(t\phi,0,s):s,t\in\{-1,1\}\}.
\]
For \(n=(1,1,1)\) the maximum of \(n\cdot x\) over this set is \(1+\phi\), attained exactly at \((0,1,\phi),(1,\phi,0),(\phi,0,1)\). These vertices are noncollinear (their determinant is \(-2\phi^2\ne0\)). Coordinate sign flips preserve \(\mathcal N\) and give the other three chosen actual facets. Here the common offset is \(\lambda=1+\phi\); in the octahedral case \(\lambda=1\).

The four planes \(n_i\cdot x=\lambda\) bound the circumscribed regular tetrahedron with vertices \(-\lambda n_i\). Thus their actual affine reflection group is the same as that of this regular tetrahedron and is dense in \(E(3)\), and the pairs are irrational hinge rotations. This applies to copies of the octahedron and icosahedron using just those four transported faces.

For completeness verify that these reduced words cannot stabilize the larger polyhedron. An octahedral symmetry fixes the center and permutes \(\pm e_i\), so is integral. An icosahedral symmetry fixes the center and permutes \(\mathcal N\); since the three vertices displayed above form a basis with determinant \(-2\phi^2\), its matrix is over \(A=\mathbb Z[\phi,1/2]\). The octahedral symmetry matrices also lie in this \(A\). In both cases \(R_i=I-\tfrac23 n_i n_i^{\mathsf T}\), so \(3R_i\) has the modular rank-one form in the common ring \(A\) modulo \((3)\). Its residue is a field, since \(x^2-x-1\) is irreducible modulo \(3\); the same computation works for the octahedron directly over \(\mathbb F_3\). Apply the modular test with \(q=3\) and adjacent dot products \(-1\). The construction of §1 applies.

## 3. Dodecahedron

Use the polar of the above icosahedron:
\[
P=\{x\in\mathbb R^3:n\cdot x\le1,\ n\in\mathcal N\}.
\]
Each displayed plane is a genuine supporting facet because \(x=n/\|n\|^2\) satisfies that inequality with equality and all others strictly. Choose
\[
n_1=(0,1,\phi),\quad n_2=(1,\phi,0),\quad n_3=(\phi,0,1),\quad
n_4=(0,-1,\phi).
\]
The vertex \(v=(1,1,1)/(1+\phi)\) lies on precisely the first three of the twelve facet planes. Indeed these are exactly the maximizers of \((1,1,1)\cdot n\) in \(\mathcal N\), and their determinant is \(-2\phi^2\ne0\). The fourth has \(n_4\cdot v=(\phi-1)/(\phi+1)<1\), so \(s_4(v)\ne v\). All four have \(\|n_i\|^2=\phi+2=\phi\sqrt5\). For distinct \(i,j\) the dot product is \(\phi\), except \(n_2\cdot n_4=-\phi\). These facts show that all pairs are nonparallel and that the angle \(\beta\) between them has \(2|\cos\beta|=2/\sqrt5\). It cannot be a rational multiple of \(\pi\), since the square \(4/5\) of \(2\cos\beta\) is not a rational algebraic integer. Thus the closure contains every hinge rotation for each chosen pair.

The first three pair axes through \(v\) have directions \(n_1\times n_2,n_2\times n_3,n_3\times n_1\); these form a basis because \(n_1,n_2,n_3\) do. Products of the rotation circles have an invertible derivative, so the closure contains all rotations about \(v\). Conjugating by \(s_4\) gives all rotations about \(w=s_4(v)\ne v\). Composing the same rotational part about one center with its inverse about the other gives a nonzero translation, and its rotational conjugates and their finite sums supply all translations. Hence the closure is \(E(3)\), as in the tetrahedral proof.

To apply the modular test, take \(A=\mathbb Z[\phi,1/2]\) and \(q=\sqrt5=2\phi-1\). The quotient \(A/(q)\) is \(\mathbb F_5\) with \(\phi\mapsto3\): \(q^2=5\) and \(2\phi=1\) in the quotient. The linear parts satisfy
\[
qR_i=qI-\frac{2}{\phi}n_i n_i^{\mathsf T}.
\]
Modulo \(q\), the scalar \(2/\phi\) is nonzero, each \(n_i\) is nonzero, and each adjacent dot product is \(\pm\phi\ne0\). A symmetry fixes the center and permutes the vertex set \(\mathcal N\) of the polar icosahedron, so its matrix is in \(M_3(A)\), again by the basis determinant \(-2\phi^2\). The modular test excludes any nonempty reduced stabilizer and §1 proves the chain.

## 4. Cube

For \([-1,1]^3\) every face reflection changes one coordinate by \(x_i\mapsto\pm2-x_i\) and leaves the others fixed. All reachable vertices lie in \((2\mathbb Z+1)^3\). No chain has dense vertices.

**Exact arithmetic check.** In the basis \(1,\phi\) the Gram matrix of the four dodecahedral normals has diagonal \((2,1)\), off-diagonal \((0,1)\) except entries \(24,42\), which are \((0,-1)\). The determinant of the first three is \((-2,-2)\), nonzero mod \(\sqrt5\) (residue 2). Their coordinate sums are \(1+\phi,1+\phi,1+\phi\); the fourth has sum \(-1+\phi\). Each of the four chosen icosahedral normals gives exactly three maximizing vertices. These identities were also replayed with integer pairs using \((a,b)(c,d)=(ac+bd,ad+bc+bd)\).


## Related Work

[Stewart (2019), p. 100](https://revista-em.unex.es/index.php/EM/article/download/2605-5686.34.1.99/69/223#page=2) observes the obstruction for cubes and asks about the other regular solids. His construction of closed chains for the non-tetrahedra uses different choices of faces and does not imply a dense chain with no repeated mirror. [Miranda (2025), §1.5.1](https://www.math.ucla.edu/~pak/papers/Miranda-thesis.pdf#page=30) discusses the distinction between linear and affine density; the proof here uses actual supporting planes. The finite-chain barycenter result for tetrahedra in the [2025 MathOverflow discussion](https://mathoverflow.net/questions/501423/properties-of-a-set-of-infinitely-stacked-regular-tetrahedra/502021) concerns a different orbit.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the construction and checked the historical sources. An additional OpenAI Dot review checked the chosen supporting planes, the rank-one products and the symmetry argument.
