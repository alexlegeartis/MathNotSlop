# Steinhaus’s dense tetrahedral chain (1956)

**Companion (Stewart, 2019).** [Dense face-reflection chains of the Platonic solids (PDF)](platonic-companion.pdf) treats the other regular solids: the octahedron, dodecahedron and icosahedron admit dense chains, but the cube does not. [Proof in Markdown](platonic-companion.md) · [LaTeX](platonic-companion.tex).

Posted by Alexey Kravatskiy · December 16, 2026

In [P 175](https://www.impan.pl/shop/en/publication/transaction/download/product/112060#page=3), Steinhaus asks whether one chain of regular tetrahedra, obtained by reflecting each tetrahedron in one of its faces and using each face as a mirror only once, can have vertices dense in a given region. The printed source dates the question to **February 29, 1956**, New Scottish Book Problem 288; it appeared in *Colloquium Mathematicum* 4 (1957), p. 243. The adjacent date and number, March 1 and Problem 290, belong to the billiard question P 176.

**Theorem.** Let \(T\) be a regular simplex in \(\mathbb R^d\), \(d\ge3\), and fix its vertex labels. Its face reflections generate a dense subgroup of the full Euclidean isometry group. Any finite face-reflection chain with no immediate reversal extends to one infinite chain with distinct reflecting hyperplanes and with every tail dense in the space of congruent labeled placements.

In particular the positions of any fixed vertex label are dense in all of \(\mathbb R^3\) for a single tetrahedral chain. The problem permits nonconsecutive simplices to overlap. With pairwise disjoint interiors, congruent simplices would be locally finite: every simplex meeting a bounded ball lies in its fixed-diameter enlargement and has the same positive volume.

## 1. Density of the affine reflection group

Write \(s_i\) for the reflection in the affine supporting hyperplane \(F_i\) of face \(i\), \(G=\langle s_0,\ldots,s_d\rangle\), and \(H=\overline G\). The product of two face reflections fixes their common codimension-two hinge pointwise and acts on the perpendicular plane by a rotation of angle \(\pm2\alpha\) modulo \(2\pi\), where \(\cos\alpha=1/d\). Indeed the centered simplex with vertices \(u_i=(d+1)e_i-\mathbf1\) in the zero-sum subspace of \(\mathbb R^{d+1}\) has normalized pairwise inner products \(-1/d\). Since \(2\cos\alpha=2/d\) is rational and not an integer, \(\alpha/\pi\) cannot be rational: otherwise \(2\cos\alpha\) would be a rational algebraic integer. Thus \(H\) contains the whole circle of rotations fixing each hinge.

At a vertex \(v\), view the issuing edges \(a_1,\ldots,a_d\) as a basis of vectors, and let \(r_i\) be the dual basis identified with vectors by the inner product. The hinge through \(v\) that omits \(a_i,a_j\) has perpendicular plane \(\operatorname{span}(r_i,r_j)\). Its infinitesimal rotation is a nonzero multiple of \(r_i\wedge r_j\). These operators form a basis of the skew-symmetric operators. The product map from the corresponding rotation circles has invertible derivative at the identity parameters, so its image contains a neighborhood of the identity in \(SO(d)\). Therefore \(H\) contains every rotation about \(v\), by connectedness of \(SO(d)\). The same holds at a different vertex \(w\).

For \(R\in SO(d)\), write \(R_v(x)=Rx+(I-R)v\). Then \(R_vR_w^{-1}\) is translation by \((I-R)(v-w)\), which is nonzero for a suitable \(R\). By conjugation, \(H\) contains every translation of this fixed length \(b>0\). Sums of two such vectors fill the ball of radius \(2b\); finite sums fill \(\mathbb R^d\). All translations and rotations are now in \(H\), and any \(s_i\) yields the other component. Hence \(H=\operatorname{Isom}(\mathbb R^d)\).

## 2. Reduced words and reflecting planes

A word is reduced if consecutive letters differ. After a similarity, use the centered vertices \(u_i\) above and the lattice \(\Lambda=\{x\in\mathbb Z^{d+1}:\sum x_i=0\}\). The linear part of \(s_i\) is \(R_i x=x-\frac2d u_i x_i\). Put \(q=d/\gcd(d,2)>1\), \(c=2/\gcd(d,2)\), and choose a prime \(p\mid q\). Then \(p\nmid c\), also when \(p=2\). Modulo \(p\) the lattice map \(qR_i\) is \(x\mapsto-c u_i x_i\). Each vector \(u_i\) and coordinate functional \(x_i\) is nonzero modulo \(p\), and \((u_j)_i=-1\) for \(i\ne j\). The reduced product of \(\ell>0\) such maps is therefore a nonzero multiple of \(x\mapsto u_{i_1}x_{i_\ell}\). Its unscaled linear part cannot preserve \(\Lambda\), since multiplication by \(q^\ell\) would then reduce to zero. A symmetry of \(T\) is a coordinate permutation and preserves \(\Lambda\). Thus no nonempty reduced word stabilizes \(T\), and two different reduced words do not represent the same isometry.

For \(g_k=s_{i_1}\cdots s_{i_k}\), the actual reflection at step \(k\) is \(g_k s_{i_{k+1}}g_k^{-1}\), in plane \(g_k F_{i_{k+1}}\). If steps \(k<j\) used the same plane, with \(u=s_{i_{k+1}}\cdots s_{i_j}\) we would have \(s_{i_{k+1}}=u s_{i_{j+1}}u^{-1}\). The right side is reduced and has length greater than one, contradicting uniqueness. Also, repeating a simplex would make a nonempty reduced suffix stabilize \(T\).

## 3. One chain

Suppose a reduced prefix \(w\) is prescribed, and let \(U\) be a nonempty open set of target isometries. Choose a nonempty reduced word \(v\) with \(g_wg_v\in U\), using group density. Pick \(a\) different from the last letter of \(w\) if there is one, and \(b\) different from both \(a\) and the first letter of \(v\). There are positive powers of \(s_as_b\) arbitrarily close to the identity. Hence some reduced extension \(w(ab)^mv\) reaches \(U\). A step with letter \(s_i\) is reflection across the corresponding face of the current placement, by the conjugation formula above.

Repeat this extension for a countable basis of open sets, listing each set infinitely often. The resulting chain is dense on every tail and never reuses a mirror. The images of the affinely independent labeled vertices uniquely and continuously determine the isometry, so this is density of placements, not just rotations.

## Related Work

- [Steinhaus, P 175 (1957), p. 243](https://www.impan.pl/shop/en/publication/transaction/download/product/112060#page=3). The source dates it to February 29, 1956.
- [Świerczkowski (1959)](https://doi.org/10.4064/cm-7-1-9-10) settles the nonclosure part. [Dekker (1959), Theorems I–III](https://ir.cwi.nl/pub/9549/9549D.pdf) proves the free-product statement and higher-dimensional nonclosure. The modular proof above is an alternative proof of this known algebraic input, following the method of [Stewart (2019), §3](https://doi.org/10.17398/2605-5686.34.1.99).
- [Maehara (1992), Theorem 4 and §7](https://doi.org/10.1016/0012-365X(92)90671-2) and [Bárány–Frankl–Maehara (1993), Remark 3](https://www.renyi.hu/~barany/cikkek/54.pdf#page=8) establish density of the union of vertices over finite chains. [RavenclawPrefect’s 2025 answer](https://mathoverflow.net/questions/501423/properties-of-a-set-of-infinitely-stacked-regular-tetrahedra/502021) concerns the barycenter orbit, not a single chain with dense labeled placements.
- [Stewart (2019), Theorem 5.2](https://doi.org/10.17398/2605-5686.34.1.99) proves density of the linear group. [Glazyrin–Pak (2022), §6.7](https://arxiv.org/pdf/2005.02555#page=19) and [Miranda (2025), §1.5.1](https://www.math.ucla.edu/~pak/papers/Miranda-thesis.pdf#page=30) distinguish the full affine density question.

## AI Usage and Review

OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the argument and checked the historical sources. A separate OpenAI Dot review checked the affine rotations, the lattice argument, and the reduced prefix extension. This is not a Lean formalization.
