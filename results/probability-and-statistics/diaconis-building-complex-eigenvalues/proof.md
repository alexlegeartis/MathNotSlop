# Complex Eigenvalues for a Building Walk (1998)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1579

Alexey Kravatskiy

Research led by OpenAI Dot

First published 26 December 2026; revised 31 December 2026.

## Abstract

We prove that a face-projection walk on a spherical building can have nonreal eigenvalues, answering a question of Diaconis (1998). Our example has 315 states, the full flags of $\mathbb F_2^4$, and equal weights on four vertices. Exact integer arithmetic gives an invariant five-dimensional span with a polynomial having three real roots and a nonreal conjugate pair. The nonreal eigenvalues persist when all admissible faces receive positive probabilities.

## The question

For a face $F$ of a spherical building, its chamber residue is the set of chambers containing it. The projection of a chamber onto $F$ is the nearest chamber in this residue, with distance measured by shortest galleries (paths through adjacent chambers). Choose faces with assigned nonnegative probabilities and move from the current chamber to its projection onto the chosen face. Having described this random walk with lower-dimensional simplices, Diaconis ([§4, pp. 195–196](https://ems.press/content/book-chapter-files/27104#page=10)) asks:

> “It is an open problem to find examples of random walks on buildings where the eigenvalues are complex.”
>
> [Diaconis, ICM, Section 4, p. 196 (1998).](https://ems.press/content/book-chapter-files/27104#page=10)

His subsequent Theorem 4.1 (p. 197) concerns the real-spectrum special case of a line-to-front walk.

**Theorem 1.** The face-projection walk on the full flags of $\mathbb F_2^4$ with equal probabilities on the four vertices specified below has a nonreal conjugate pair of eigenvalues. Such walks also exist with strictly positive probabilities on every nonempty proper face; indeed this remains true if the empty subflag and full chambers are also allowed.

## The four vertices and their projections

*Proof.* Identify each vector of $\mathbb F_2^4$ with its integer code in $\{0,\ldots,15\}$, with bitwise XOR as addition. Encode a subspace $U$ by the mask 

$$
m(U)=\sum_{u\in U}2^u.
$$

 A vertex is a proper nonzero subspace and a chamber is a full flag $(L,P,H)$ with dimensions $(1,2,3)$ and $L\subset P\subset H$. Adjacent chambers differ in exactly one coordinate. This is the standard spherical building of type $A_3$ over $\mathbb F_2$ (Abramenko and Brown ([§4.3](https://doi.org/10.1007/978-0-387-78835-7)); Lécureux ([Example 1.13, arXiv v1, p. 6](https://arxiv.org/abs/0907.2033v1))).

Choose the following four vertices, each with probability $1/4$: 

$$
\begin{array}{c|r}
\text{Vertex}&\text{Mask}\\\hline
\operatorname{span}(1,10)&3075\\
\operatorname{span}(1,6,10)&15555\\
\operatorname{span}(2,4)&85\\
\operatorname{span}(3,12)&36873
\end{array}
$$

 We specify an exact finite enumeration and a local certificate for each nearest projection; thus the spectral computation concerns the actual flag walk, not an arbitrary supplied transition matrix.

1.  Begin with the zero-subspace mask $1$. For each of the 16 vectors $a$, adjoin $a$ to every currently generated subspace $U$, retaining the old subspaces as well and removing duplicates. Adjoining produces $U\cup(a+U)$. Every subspace is obtained: selecting precisely the processed vectors that belong to a target subspace stays inside that subspace and eventually includes all its elements. There are 67 distinct subspaces, including zero and the whole space. The enumeration is checked by validity and closure under all $67\cdot16$ adjoining operations.

2.  Enumerate all mask triples with cardinalities $2,4,8$ and consecutive inclusions. Sort them lexicographically. There are exactly 315 distinct triples. Binary decoding is bijective and respects vector addition, so this is precisely the set of full flags.

3.  For each coordinate, group flags with the other two coordinates fixed. Each such panel has three flags, since the missing step amounts to choosing a line in a two-dimensional binary quotient. Each chamber lies in three panels and there are 315 panels. The panel keys (coordinate and the two fixed masks) are distinct. Checking the key and membership of the indicated panel for every chamber and coordinate certifies that every adjacency is covered.

4.  For each selected vertex $c$, mark its residue $R_c$ (the flags containing it). Successive graph layers from this residue determine distances. For each chamber $x$, keep a label $p_c(x)$, starting with $p_c(x)=x$ on the residue; at the next layer choose a neighbor in the previous layer and inherit its label. One can choose the lexicographically first such neighbor. The following local tests certify the distance $d(x)$ and nearest-projection label $p(x)=p_c(x)$, irrespective of the particular descending neighbors:

    -   $p(x)\in R_c$; $d(x)=0$ if and only if $x\in R_c$, and there $p(x)=x$.

    -   For every ordered adjacent pair $x,y$, $d(x)\le d(y)+1$; when equality holds, $p(x)=p(y)$.

    -   When $d(x)>0$, the indicated neighbor $n(x)$ is adjacent to $x$ and $d(n(x))+1=d(x)$.

    The tests succeed for all 315 chambers and all four residues, of sizes $9,21,9,9$, respectively.

Indeed the edge inequality implies that a gallery from $x$ to $R_c$ has length at least $d(x)$. Repeated descending steps reach the residue in exactly $d(x)$ steps, with unchanged label, so the endpoint is $p_c(x)$. A shortest gallery to any residue chamber must descend at every step, again preserving the label. This proves that $p_c(x)$ is the unique nearest chamber. The argument uses only the checked local data for the four specified vertices.

## An integer spectral certificate

Let $E$ be the lexicographically ordered list of flags containing at least one of the selected vertices. The exact enumeration gives $|E|=45$; every projected chamber belongs to $E$. On column functions on $E$ define 

$$
(Mf)(x)=\sum_{c=0}^{3} f(p_c(x)).
$$

 Thus $M/4$ is the restricted transition operator. Define $v$ on $E$ to be zero except for the following flag masks: 

$$
\begin{array}{r|lll}
 v=+1&(3,195,15555)&(3,3075,3855)&(3,3075,15555)\\
 &(3,3075,52275)&(3,12291,15555)&(65,195,15555)\\
 &(129,195,15555)&(4097,12291,15555)&(8193,12291,15555)\\[2pt]
 v=-1&(5,85,255)&(9,36873,61455)&(17,85,255)\\
 &(65,85,255)&(4097,36873,61455)&(32769,36873,61455)
\end{array}
$$

 Write $v_k=M^k v$ for $0\le k\le5$. In every row the recurrence 

$$
v_{k+1}(x)=\sum_{c=0}^3 v_k(p_c(x))
$$

 determines the next integer column. Exact arithmetic gives, in every one of the 45 rows, 

$$
v_5-6v_4+8v_3+4v_2-7v_1+2v_0=0. \tag{1}
$$

 At zero-indexed rows $0,1,5,6,17$ the minor of columns $v_0,\ldots,v_4$ is 

$$
A=\begin{pmatrix}
1&0&2&6&22\\
1&0&0&4&18\\
-1&0&1&4&17\\
0&-1&0&-1&2\\
1&1&2&5&16
\end{pmatrix}.
$$

 Laplace expansion gives $\det A=76$. An integer dual certificate also gives direct coefficient extraction: 

$$
D=\begin{pmatrix}
8&16&-40&12&12\\
-102&24&16&18&94\\
0&-38&0&38&38\\
70&-12&-8&-66&-66\\
-16&6&4&14&14
\end{pmatrix},\qquad DA=76I_5.
$$

 Thus $v_0,\ldots,v_4$ are independent. In particular, if 

$$
\ell(f)=-16 f(0)+6 f(1)+4 f(5)+14 f(6)+14 f(17),
$$

 then $\ell(v_0)=\cdots=\ell(v_3)=0$ and $\ell(v_4)=76$. These computations check the initial column, 225 recurrence cells, 45 entries of (1), the 25 minor entries and the determinant and dual certificate. They are entirely integral.

Set 

$$
P(X)=X^5-6X^4+8X^3+4X^2-7X+2.
$$

 Equation (1) gives $P(M)v=0$. The five independent columns span an invariant subspace of $M$. We will construct eigenvectors directly from the polynomial relation rather than computing a larger characteristic polynomial.

## Three real roots and a nonreal pair

The values of $P$ at the endpoints of three disjoint intervals are 

$$
\begin{array}{c|rrrrrr}
x&-1&0&2&3&7/2&5\\\hline
P(x)&-2&2&4&-10&-181/32&442
\end{array}
$$

 The intermediate value theorem supplies three distinct real roots $a,b,c$. Divide out their three linear factors, leaving a nonzero real quadratic $q$.

For a real polynomial $f$, put $\mathcal L(f)=(f')^2-ff''$. The product rule gives 

$$
\mathcal L(fg)=g^2\mathcal L(f)+f^2\mathcal L(g).
$$

 A constant has $\mathcal L=0$ and a monic linear factor has $\mathcal L=1$; a polynomial split into real linear factors therefore has $\mathcal L\ge0$ on the real axis. However at $x=1/2$, 

$$
P=5/32,\qquad P'=5/16,\qquad P''=33/2,
$$

 which gives $\mathcal L(P)=-635/256<0$. The residual quadratic $q$ cannot split over the reals. Write $q(X)=AX^2+BX+C$, $A\ne0$, and $\Delta=B^2-4AC$. If $\Delta\ge0$, the real quadratic formula gives a real splitting of $q$, a contradiction. Thus $\Delta<0$, and 

$$
z=\frac{-B+i\sqrt{-\Delta}}{2A}
$$

 is a nonreal complex root of $q$ and hence of $P$. Its conjugate is also a root. Together with the three real roots these are five distinct roots of the degree-five polynomial $P$, and all are simple.

## Eigenvectors on the full flag space

For either nonreal root $z$ of $P$, define 

$$
\begin{aligned}
w_z={}&v_4+(z-6)v_3+(z^2-6z+8)v_2\\
&+(z^3-6z^2+8z+4)v_1\\
&+(z^4-6z^3+8z^2+4z-7)v_0.
\end{aligned}
$$

 This is $(P(X)/(X-z))(M)v$, by polynomial division. Equation (1) therefore gives $Mw_z=z w_z$. Also $\ell(w_z)=76$, so $w_z\ne0$.

Since $z\ne0$, define a function on all 315 full flags by 

$$
g_z(x)=z^{-1}\sum_{c=0}^3 w_z(p_c(x)).
$$

 On $E$ this restricts to $w_z$, so it is nonzero. As every projection lands in $E$, summing its four projected values gives $z g_z(x)$. Hence $g_z$ is an eigenfunction of the full row-stochastic transition matrix with eigenvalue $z/4$, which is not real. The other root yields its conjugate eigenvalue.

## Positive probabilities on every face

For this companion we allow any finite family of admissible faces containing the four vertices. In particular the family may consist of all proper nonempty faces (the lower-dimensional simplices of the source), or all subflags including the chambers and empty subflag. A face residue consists of the full flags extending it. The standard building projection theorem gives a unique closest chamber in every such residue (Tits ([§3.19](https://doi.org/10.1007/978-3-540-38349-9)); Abramenko and Brown ([Proposition 5.34](https://doi.org/10.1007/978-0-387-78835-7)); see Lécureux ([Definition 1.24, arXiv v1, p. 8](https://arxiv.org/abs/0907.2033v1)) for spherical residues and Caprace ([§2](https://doi.org/10.4064/fm224-1-2)) for the general chamber projection). Here every subflag extends to a full flag, and the residues are spherical because the Weyl group is finite.

Let $w_0$ be the original distribution concentrated on the four vertices, and let $u$ be the uniform distribution on the enlarged family. For $0<t<1$ put 

$$
w_t=(1-t)w_0+tu.
$$

 It has strictly positive weights summing to one. The associated matrix is $A_t=(1-t)A_0+tA_u$. All matrices here are row stochastic, so $|A_t(i,j)-A_0(i,j)|\le t$. The spectrum of a finite matrix is continuous in the entries, counting multiplicities (Texier ([Proposition 1.1, p. 250](https://doi.org/10.4171/LEM/64-3/4-1))). Take a disk about the already constructed nonreal eigenvalue of $A_0$, disjoint from the real axis and containing no distinct eigenvalue of $A_0$. Every sufficiently close matrix has an eigenvalue in this disk, even if the original eigenvalue has multiplicity greater than one. Taking $t>0$ sufficiently small proves the positive-weight claim. ◻

The source's line-to-front theorem, and the real-spectrum results for left-regular bands of Brown ([§3, §5](https://arxiv.org/abs/math/0006145v1)), concern different models. No minimum rank or minimum number of vertices is asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/probability-and-statistics/diaconis-building-complex-eigenvalues/lean) verifies the explicitly given four-vertex walk on actual full flags of $\mathbb F_2^4$, including all selected nearest projections, the integer certificate, the root count and the nonreal eigenvalue, without additional mathematical premises. The identification of the flag complex as the standard spherical building is the usual classical model, not a formalization of arbitrary building axioms.

The positive-probability companion is checked with two explicit established external theorem arguments: unique nearest projection onto each face residue, and persistence of a nonreal eigenvalue under sufficiently small entrywise perturbations of a finite real matrix. Both are stated and applied above. They are not additional premises of the original four-vertex example.

## AI Usage

OpenAI Dot found the explicit example and integer certificate, and developed the mathematical argument. During formalization it replaced the original Sturm calculation by a direct proof from three sign changes and the quadratic discriminant, and verified the projection and eigenfunction certificates.

## AI Reviewers

A separate AI reviewer checked the original question and mathematical proof. A subsequent independent AI reviewer reconstructed the full finite model and the certificate, checked the revised proof and the two external inputs for the companion, and replayed all 29 Lean modules. No human expert review is claimed.

## Revision history

Compared with the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/diaconis-building-complex-eigenvalues/note.pdf), the note gives explicit local projection certificates, a simpler exact root-count proof and the full eigenfunction lift. The example and conclusions are unchanged.

## References

1. Peter Abramenko and Kenneth S. Brown. *Buildings: Theory and Applications*, volume 248 of Graduate Texts in Mathematics. Springer, 2008.  
   [doi:10.1007/978-0-387-78835-7](https://doi.org/10.1007/978-0-387-78835-7)
2. Kenneth S. Brown. Semigroups, rings, and Markov chains. *Journal of Theoretical Probability*, 13(3):871–938, 2000.  
   [doi:10.1023/A:1007822931408](https://doi.org/10.1023/A:1007822931408) · [arXiv:math/0006145v1](https://arxiv.org/abs/math/0006145v1)
3. Pierre-Emmanuel Caprace. Automorphism groups of right-angled buildings: Simplicity and local splittings. *Fundamenta Mathematicae*, 224(1):17–51, 2014.  
   [doi:10.4064/fm224-1-2](https://doi.org/10.4064/fm224-1-2) · [arXiv:1210.7549v2](https://arxiv.org/abs/1210.7549v2)
4. Persi Diaconis. From shuffling cards to walking around the building: An introduction to modern Markov chain theory. In *Proceedings of the International Congress of Mathematicians, Berlin, 1998, Volume I*, Documenta Mathematica, Extra Volume ICM 1998, pp. 187–204, 1998.  
   [doi:10.4171/DMS/1-1/3](https://doi.org/10.4171/DMS/1-1/3)
5. Jean Lécureux. Amenability of actions on the boundary of a building. *International Mathematics Research Notices*, 2010(17):3265–3302, 2010.  
   [doi:10.1093/imrn/rnp241](https://doi.org/10.1093/imrn/rnp241) · [arXiv:0907.2033v1](https://arxiv.org/abs/0907.2033v1)
6. Benjamin Texier. Basic matrix perturbation theory. *L'Enseignement Mathématique*, 64(3–4):249–263, 2018.  
   [doi:10.4171/LEM/64-3/4-1](https://doi.org/10.4171/LEM/64-3/4-1)
7. Jacques Tits. *Buildings of Spherical Type and Finite BN-Pairs*, volume 386 of Lecture Notes in Mathematics. Springer, 1974.  
   [doi:10.1007/978-3-540-38349-9](https://doi.org/10.1007/978-3-540-38349-9)
