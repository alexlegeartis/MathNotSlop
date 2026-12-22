#### The question.

Schulte and Weiss asked in Problem 22 of (Schulte and Weiss 2006):

> Describe the realization cones for regular toroids of arbitrary rank. *Schulte–Weiss, Problem 22 (2006); paraphrase.*

Monson (Monson 2024, Theorems 4.16, 5.4 and 6.1–2) resolved the higher-rank cubic families, extending (Burgiel and Stanton 2000; Monson and Weiss 1999, 2000). We treat the two rank-five $F_4$ families left open in his closing discussion, including degenerate realizations.

#### The exceptional families.

Use McMullen–Schulte’s classification (McMullen and Schulte 2002, vol. 92, sec. 6E). Let $$L=\mathbb Z^4\cup\bigl(\mathbb Z^4+\tfrac12(1,1,1,1)\bigr),\qquad
 D_4=\{z\in\mathbb Z^4:\textstyle\sum_i z_i\equiv0\pmod2\}.$$ The two honeycombs are the Voronoi tessellation of $L$ and its dual, of types $\{3,4,3,3\}$ and $\{3,3,4,3\}$, respectively. The standard identifications are $\Lambda=sL$ and $\Lambda=sD_4$, $s\ge2$. Write $T=L/\Lambda$ for the finite translation group and $W=\{w\in O(4):wL=L\}$ for the linear symmetry group. The automorphism group of each quotient is $G=T\rtimes W$. The dual honeycomb has one vertex orbit under translations (the centers $L$); the Voronoi honeycomb has three. In the first case use $q_1=0$. In the second use the three representatives $(e_1+e_i)/2$, $i=2,3,4$, where $e_i$ are the standard coordinate vectors.

For completeness the cell at $0$ is the intersection of $|x_i|\le1/2$ and $\sum_i|x_i|\le1$. These inequalities are necessary from the lattice vectors $\pm e_i$ and the sixteen half-diagonals. They suffice: for integral $z$ they give $x\cdot z\le\sum_i|z_i|/2\le\|z\|^2/2$; when $|z_i|=1/2+k_i$, $k_i$ nonnegative integral, they give $x\cdot z\le(1+\sum_i k_i)/2\le\|z\|^2/2$. The vertices are exactly $(\pm e_i\pm e_j)/2$ for $i<j$: in each orthant the constraints give only the origin, the single-coordinate half-vectors, and those two-coordinate half-vectors as possible vertices; the first two are midpoints of other feasible points, and the two-coordinate half-vectors are extreme by the saturated box constraints and the sum constraint. Modulo $\mathbb Z^4$, signs disappear and the six two-element supports pair by complementation modulo $L$. This gives the stated three orbits.

#### Explicit cone.

Let $r=1$ or $3$ be the number of translation orbits. Index vertices by $(i,t)$, $1\le i\le r$, $t\in T$, with representatives $q_i$. If $g\in G$ has linear part $w_g$ and sends $q_i$ to $q_{\pi_g(i)}+a_g(i)$ modulo $\Lambda$, its action is $$g(i,t)=(\pi_g(i),w_gt+a_g(i)).$$ For a character $\chi:T\to\mathbb C^\times$ put $g\chi=\chi\circ w_g^{-1}$, and define the explicit unitary monomial matrix $$M_g(\chi)e_i=(g\chi)(a_g(i))e_{\pi_g(i)}$$ on $\mathbb C^r$, with $e_i$ now its standard basis.



**Theorem 1**. *Take one character $\chi$ per orbit under $G$. For each representative take a Hermitian PSD $r\times r$ matrix $H_\chi$ subject to the following linear equations: $$\begin{aligned}
 M_g(\chi)H_\chi M_g(\chi)^*&=H_\chi &&(g\chi=\chi),\\
 M_j(\chi)H_\chi M_j(\chi)^*&=\overline{H_\chi} &&(j=-I),\\
 H_1(1,\ldots,1)^\mathsf{T}&=0 &&(\chi=1).
\end{aligned}$$ The product of these cones is linearly isomorphic to the realization cone. Here $j$ denotes central inversion about the primal lattice vertex $0$. Extend the blocks by $H_{g\chi}=M_g(\chi)H_\chi M_g(\chi)^*$, and set $$K_{(i,t),(i',u)}
   = |T|^{-1}\sum_\chi \overline{\chi(t)}(H_\chi)_{ii'}\chi(u).$$ The squared distances are $D_{ab}=K_{aa}+K_{bb}-2K_{ab}$, and the affine dimension is $\sum_\chi\operatorname{rank}H_\chi$.*





*Proof.* A centered equivariant Euclidean realization has a real positive semidefinite Gram matrix commuting with the vertex-permutation action and killing the constant vector. Conversely the columns of the real positive semidefinite square root of any such matrix give a centered equivariant realization with that Gram matrix. Squared distances and centered Gram matrices recover each other linearly by double centering.

In the complexification, the vectors $$f_{\chi,i}=|T|^{-1/2}\sum_{t\in T}\overline{\chi(t)}\,e_{(i,t)}$$ diagonalize translations. A matrix commuting with translations therefore splits into Hermitian blocks $H_\chi$ of order $r$; positivity is tested separately in each. Changing the summation variable by $t\mapsto w_gt+a_g(i)$ gives $g f_{\chi,i}=(g\chi)(a_g(i))f_{g\chi,\pi_g(i)}$. Thus commuting with $G$ is precisely the block transport condition; transport is well defined by the stabilizer equations. Conjugation sends $f_{\chi,i}$ to $f_{\bar\chi,i}$, and $j\chi=\bar\chi$; the stated reality equation propagates to all blocks because the permutation representation is real. Only the trivial character block contains the constant vector, where centering is the last constraint. Fourier inversion gives the formula for $K$, and the rank of the Gram matrix is the affine dimension of the realization. ◻



The conditions involve PSD matrices of order at most three and need no character table. For the one-orbit dual family the cone is a nonnegative orthant with one ray per nontrivial point-group orbit $O$ of characters. Its ray distances are proportional to $\sum_{\chi\in O}(1-\operatorname{Re}\chi(t))$, and the pure affine dimension is $|O|$.

#### A genuinely matrix-valued factor.

For each identification-lattice type in the three-orbit family, the cone is not polyhedral for all sufficiently large $s$. Choose $\lambda\in L^*$ with trivial stabilizer in $W$, possible by avoiding finitely many proper linear subspaces. The character $\chi_s(t)=\exp(2\pi i\lambda(t)/s)$ is well defined for $\Lambda=s\Lambda_0$ with $\Lambda_0\subseteq L$. Its point-group stabilizer is trivial for large $s$: for $w\ne I$ the fixed nonzero lattice vector $w\lambda-\lambda$ cannot belong to $sL^*$ for arbitrarily large $s$. In particular $\chi_s\ne\bar\chi_s$. Translations act as scalars on the block, so impose no restriction. The conjugate-linear map $\mathrm{conj}\circ M_j(\chi_s)$ on the block is an antiunitary involution, since $j^2=1$ and the global permutation action is real. In an orthonormal basis of its fixed real space the reality condition says exactly that $H_{\chi_s}$ is real symmetric. This orbit factor is therefore the full real $3\times3$ PSD cone, which has infinitely many rank-one extreme rays. The total cone, a product with this factor, is not polyhedral.

# Related Work

Ladisch (Ladisch 2016) established the general PSD-factor theorem. The contribution here is the explicit Fourier formula for the two omitted $F_4$ families, not a new representation-theoretic theorem or cell model. No historical priority claim is made.

# AI Usage

OpenAI Dot developed the translation Fourier blocks, derived the reality and distance formulas, and prepared the proof.

# AI Reviewers

An independent OpenAI Dot review checked the block action and cone equivalence, the exceptional Voronoi orbit count, and the separation between the cubic results already proved by Monson and his two omitted families.





Burgiel, Heidi, and Dennis Stanton. 2000. “Realizations of Regular Abstract Polyhedra of Types $\{3,6\}$ and $\{6,3\}$.” *Discrete & Computational Geometry* 24. <https://doi.org/10.1007/s004540010030>.





Ladisch, Frieder. 2016. “Realizations of Abstract Regular Polytopes from a Representation Theoretic View.” *Aequationes Mathematicae* 90: 1169–93. <https://arxiv.org/abs/1604.07066>.





McMullen, Peter, and Egon Schulte. 2002. *Abstract Regular Polytopes*. Vol. 92. Encyclopedia of Mathematics and Its Applications. Cambridge University Press.





Monson, Barry. 2024. “Realizations of Higher Rank Toroids.” *Ars Mathematica Contemporanea*. <https://doi.org/10.26493/2590-9770.1595.d70>.





Monson, Barry, and Asia Ivić Weiss. 1999. “Realizations of Regular Toroidal Maps.” *Canadian Journal of Mathematics* 51: 1240–57.





———. 2000. “Realizations of Regular Toroidal Maps of Type $\{4,4\}$.” *Discrete & Computational Geometry* 24: 453–65. <https://doi.org/10.1007/s004540010048>.





Schulte, Egon, and Asia Ivić Weiss. 2006. “Problems on Polytopes, Their Groups, and Realizations.” arXiv:math/0608397v1, Problem 22. <https://arxiv.org/abs/math/0608397>.




