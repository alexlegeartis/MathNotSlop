# Isometry groups of complex hereditarily indecomposable spaces (2011)

**Abstract.** We prove that the isometry group of every complex hereditarily indecomposable Banach space acts nearly trivially, answering a conjecture of Ferenczi and Rosendal. A finite-dimensional part accounts for all nonscalar action. The proof reduces the group to a locally finite action and uses the classification of primitive finitary linear groups to rule out infinite-dimensional simple modules. We also answer their uniform-rank question: a bound $m\ge 1$ on the ranks of the displacements gives a common range of dimension at most $2m-1$.

A Banach space is *hereditarily indecomposable* (HI) if no closed subspace is a topological direct sum of two infinite-dimensional closed subspaces. A group of linear isometries acts *nearly trivially* if it preserves a closed splitting $X=E\oplus N$ with $E$ finite-dimensional and acts on $N$ by scalars. Ferenczi and Rosendal asked whether this holds for the full isometry group of every complex HI space ([Conjecture 8.1](https://arxiv.org/pdf/1106.5020v1#page=34)). Their earlier theorem covered separable reflexive complex HI spaces without a Schauder basis ([Corollary 6.8](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=45)). The common splitting is also the stronger assertion in [Problem 5.10](https://arxiv.org/pdf/2012.08344v1#page=46).

**Theorem 1.** *For every complex HI Banach space and every equivalent norm, the full group of surjective complex-linear isometries acts nearly trivially.*

## Finite stages and a bound on the moved subspace

Call a linear automorphism *finitary* if $g-I$ has finite rank. For a group $G$ of such operators, set

$$
F_G=\operatorname{span}\{(g-I)x:g\in G,\ x\in X\},\qquad
H_G=\bigcap_{g\in G}\ker(g-I).
$$

The following also answers Ferenczi and Rosendal’s [Problem 8.10](https://arxiv.org/pdf/1106.5020v1#page=37).

**Proposition 2.** *Let $G$ be a bounded subgroup of automorphisms of a real or complex Banach space. If $\operatorname{rank}(g-I)\le m$ for all $g\in G$, where $m$ is a positive integer, then $\dim F_G\le 2m-1$ and $X=F_G\oplus H_G$. No closure or separability assumption is needed. The bound is attained when $m$ is a power of two.*

*Proof.* We first record the finite-stage construction, cf. ([Lemmas 3.7–3.8](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=19)). Renorm by $\sup_{g\in G}\|gx\|$ to make the action isometric. For a finite $S\subset G$, let $K_S$ be the operator-norm closure of $\langle S\rangle$. Put $B=\bigcap_{s\in S}\ker(s-I)$ and $D=\sum_{s\in S}(s-I)X$. The group fixes $B$ pointwise, and the identity $gh-I=(g-I)h+(h-I)$ and its inverse version show that $(g-I)X\subset D$ for $g\in\langle S\rangle$. If $U$ is a finite-dimensional complement of $B$, then $U+D$ is finite-dimensional and invariant. Restriction to $U+D$ identifies the norm closure with a compact subgroup of a finite-dimensional isometry group: convergence on $U+D$ implies operator-norm convergence on $X=U\oplus B$, where the action on $B$ is fixed. The limit operators are surjective isometries, by the inverse perturbation criterion. In particular $K_S$ is a compact matrix Lie group and $F_{K_S}\subset D$.

For any closed subgroup $K$ of a stage $K_S$, its normalized Haar mean $M_K=\int_K k\,dk$ projects onto $H_K$ with kernel $F_K$. Indeed $M_K(k-I)=0$ by Haar invariance, and $x-M_Kx\in F_K$ since $F_K$ is finite-dimensional. For $K\subset L$ in a common stage, $M_KM_L=M_LM_K=M_L$. Consequently $P_K=I-M_K$ and $P_L=I-M_L$ satisfy $P_KP_L=P_LP_K=P_K$. If their ranges are equal then $P_K=P_L$.

Suppose now that all $k\in K$ have $\operatorname{rank}(k-I)\le m$. On $F_K$, each $k$ is diagonalizable with eigenvalues of modulus one, after complexification if necessary, by averaging an inner product. Its displacement has trace with real part at most $2m$. Since $M_K$ vanishes on $F_K$,

$$
\dim F_K=\int_K \operatorname{Re}\operatorname{tr}_{F_K}(I-k)\,dk < 2m.
$$

The inequality is strict because the integrand is continuous, vanishes at $I$, and Haar measure is positive on every nonempty open set. The zero-rank case gives $F_K=0$.

The rank bound for $G$ passes to every $K_S$: rank at most $m$ is closed even in the strong operator topology, by testing nonvanishing minors on finitely many vectors and functionals. Thus the directed family $F_{K_S}$ has a member of maximum dimension, and every larger stage has the same moved space and the same complementary projection. Each element of $G$ belongs to such a larger stage, proving the bound and splitting. This last argument also gives the splitting whenever $F_G$ is known to be finite-dimensional.

For sharpness, let $(\mathbb Z/2\mathbb Z)^j$ act by the sum of its $2^j-1$ nontrivial real sign characters, with the usual Euclidean norm. Each nonidentity element has displacement rank $m=2^{j-1}$, and the common moved space has dimension $2^j-1$. One may append any fixed summand. ◻

## Reduction to a locally finite group

Work on an infinite-dimensional complex HI space with its proposed norm. It contains no unconditional basic sequence, since the even and odd subsequences would give a forbidden splitting. By Gowers and Maurey ([Section 4](https://arxiv.org/pdf/math/9205204#page=23)), every bounded operator is scalar plus strictly singular. Ferenczi and Rosendal ([Theorem 6.6 and proof of Corollary 6.7](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=45)) then give $\operatorname{Isom}(X)=\mathbb{T}G$, where $G$ is the subgroup of the finitary isometries and $\mathbb T=\{\lambda\in\mathbb C:|\lambda|=1\}$. The group $G$ is operator-norm closed: a norm limit of its elements is an isometry and a compact perturbation of $I$, so its scalar-plus-finite-rank form must have scalar $1$.

Baire’s theorem applied to the closed sets $\{g\in G:\operatorname{rank}(g-I)\le d\}$, followed by translation of an interior point to $I$, gives a neighborhood of $I$ in $G$ on which $\operatorname{rank}(g-I)\le R$ for some integer $R$; cf. ([Lemma 5.7](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=37)). For every finite $S\subset G$, the connected component $K_S^0$ of $I$ is contained in $G$. On the finite-dimensional representation $F_{K_S}$, the $(R+1)$-minors of $k-I$ are analytic functions on the connected matrix Lie group $K_S^0$. They vanish near $I$, hence everywhere. Since $K_S$ fixes $H_{K_S}$ pointwise, the same rank bound holds on $X$. The trace bound above now bounds $\dim F_{K_S^0}$ uniformly.

Choose $S_0$ maximizing $\dim F_{K_S^0}$ and let $J=\bigcup_{S}K_S^0$. This is a directed union of subgroups and is normal in $G$: conjugation carries each stage to the stage generated by the conjugate set. Enlarging $S_0$ leaves the moved space and its complementary projection unchanged. The construction of Section 1 therefore gives $X=E_0\oplus Y$ with $E_0=F_J$ finite-dimensional and $Y=H_J$. Both spaces are $G$-invariant. The action of $K_S$ on $Y$ factors through the finite group $K_S/K_S^0$. Thus the restricted image $L=G|_Y$ is locally finite, meaning that each finitely generated subgroup is finite, and it still consists of finitary isometries.

## Irreducible locally finite actions

**Lemma 3.** *Let $V$ be an infinite-dimensional complex normed space. If a locally finite group acts on $V$ by finitary linear isometries and the action is algebraically irreducible, then $V$ contains a sequence which is an unconditional basic sequence in its closed span in the completion.*

*Proof.* Pass to the faithful image of the group, denoted by $L$. To be primitive here means to have no nontrivial algebraic direct-sum decomposition into nonzero subspaces permuted transitively by $L$.

In the imprimitive case write $V=\bigoplus_{i\in I}V_i$ for such a decomposition. A moved block is finite-dimensional by injectivity of $g-I$ on it. All blocks then have the same finite dimension, and $I$ is infinite. Each $g-I$ has range in a sum of finitely many blocks, since a basis of its range has finite support in the algebraic direct sum. Outside that finite set of indices, the $i$-component of $(g-I)V_i$ is zero. This forces $g$ to fix those blocks pointwise. The blocks on which $g$ acts nonidentically form a finite invariant block sum.

Choose a nonidentity $g$, with finite block support $S$. Given a finite $R\subset I$, one can send $S$ disjointly from $R$ by an element of $L$. To see this for $R\ne\varnothing$, place in one finite subgroup enough elements to give each $i\in S$ more than $|S||R|$ distinct images, using transitivity on the infinite set and local finiteness. A uniform element of that subgroup sends $i$ into $R$ with probability less than $1/|S|$; a union bound proves the claim. Thus we can choose conjugates $g_j$ of $g$ on pairwise disjoint supports. Take a unit eigenvector $v_j$ there with eigenvalue different from $1$, which exists since $g_j$ is nonidentity and has finite order. Each $g_i$ fixes $v_j$ for $i\ne j$.

In the primitive case the characteristic-zero classification ([Wehrfritz (2001)](https://academic.oup.com/plms/article-abstract/83/1/71/1497755)) says that an infinite-dimensional locally finite primitive group of finitary linear maps is a finitary alternating or symmetric group on an infinite set $\Omega$. We only use its subgroup of finitary even permutations. Take involutions $g_j$ corresponding to double transpositions on disjoint four-element subsets $S_j\subset\Omega$. The finitary alternating group on $\Omega\setminus S_j$ commutes with $g_j$, so it acts on $D_j=(g_j-I)V$, which is nonzero and finite-dimensional. This action is trivial. Indeed the finitary alternating group on an infinite set is simple, by simplicity of the finite alternating groups on sufficiently large finite subsets. It admits no faithful finite-dimensional complex representation: it contains elementary abelian $2$-groups of arbitrary rank, and simultaneous diagonalization gives a dimension lower bound equal to the rank of each such subgroup. Consequently $g_i$ fixes $D_j$ pointwise for $i\ne j$. Take any unit $v_j\in D_j$; then $g_jv_j=-v_j$.

In both cases the average of the powers of $g_j$ over its finite cyclic group is a contraction which kills $v_j$ and fixes the other $v_i$. These vectors are linearly independent, by applying $I$ minus the average to a finite relation. Products of the contractions give every suppression projection on each finite span with norm at most one. The uniform bound gives an unconditional basic sequence in the closure of their span. ◻

## The moving part is spanned by finite-dimensional modules

Use $L=G|_Y$ from Section 2, and set $A=\operatorname{span}_{\mathbb C}\{l-I:l\in L\}$, an algebra by the product identity. For a finite subgroup $F\subset L$, let $A_F$ be the same span over $F$. It has unit $p_F=I-|F|^{-1}\sum_{l\in F}l$, which projects onto the finite-dimensional moved space. On $p_FY$ choose an $F$-invariant inner product by averaging. Taking adjoints there and using that all $A_F$ vanish on the fixed complement gives

$$
\left(\sum_i c_i(l_i-I)\right)^*=\sum_i\overline{c_i}(l_i^{-1}-I).
$$

The formula is independent of the presentation because any finite list in $L$ belongs to a common finite subgroup. It defines an involution on $A$.

A projection in $A$ is a self-adjoint idempotent, and it is *minimal* if it is nonzero and contains no proper nonzero subprojection in $A$. By rank descent, each projection is a finite orthogonal sum of minimal ones. For a minimal projection $e$, if $a=ae\ne0$, then $a^*a=\lambda e$ with $\lambda>0$: in a common finite stage this is a nonzero positive operator on $eY$, and two distinct eigenvalues would give a proper spectral subprojection in $A$ by polynomial calculus with unit $e$.

If $v\in eY\setminus\{0\}$, the algebraic module $Av$ is simple. For any nonzero $w=av$, replace $a$ by $ae$; then $a^*w=\lambda v$. So every nonzero $w\in Av$ generates the module. It is invariant and algebraically irreducible under $L$, since $la=a+(l-I)a$ and $L$-invariant subspaces are $A$-invariant. The action is nontrivial because $ev=v\ne0$. Lemma 3 implies that $Av$ is finite-dimensional, since $Y$ is HI. Finally, the algebraic span $AY$ of the ranges of elements of $A$ is spanned by such modules: any vector in it lies in $p_FY$ for a common finite subgroup $F$, and $p_F$ splits into finitely many minimal projections.

## Compact closure and the common splitting

Let $Z=\overline{AY}$. Every $L$-orbit on $Z$ is relatively norm compact: this holds on the finite sums of the finite-dimensional invariant modules above and passes to norm limits since the action is isometric. The strong operator closure $K$ of $L|_Z$ is a compact group of surjective isometries. Indeed the evaluation map takes values in the compact product $\prod_{z\in Z}\overline{Lz}$, where its limits are linear isometries. Given a convergent net, pass to a subnet for which the inverses also converge in this product; both products converge to the identity by uniform boundedness, so the limits are mutual inverses. Multiplication and inversion are continuous in the strong operator topology on this group. This is the almost-periodic compactness used in ([Proposition 3.2](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=11)); unlike ([Theorem 3.11](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=20)), we do not assume separability of the dual or that the restricted group is already strongly closed.

Suppose $Z$ is infinite-dimensional. Since it is complex HI, each $k\in K$ equals $\lambda(k)I$ plus a finite-rank operator. The scalar $\lambda(k)\in\mathbb T$ is unique and multiplicative. We verify continuity. For $d\ge0$, the set

$$
C_d=\{k\in K:\exists t\in\mathbb T,\ \operatorname{rank}(k-tI)\le d\}
$$

is closed by strong closedness of the rank cutoff and compactness of $\mathbb T$. These sets cover $K$. Baire and translation therefore give an open neighborhood $U$ of $I$ on which $\operatorname{rank}(k-\lambda(k)I)\le 2d$ for some $d$. For each open arc $J$ about $1$ in $\mathbb T$, the set of $k$ with $\operatorname{rank}(k-tI)\le 2d$ for some $t\in\mathbb T\setminus J$ is compact and omits $I$. Removing it from $U$ gives an identity neighborhood on which $\lambda(k)\in J$. This proves continuity at $I$, hence everywhere. Since $\lambda=1$ on the dense group $L|_Z$, it is identically $1$.

Finitely many translates of $U$ cover $K$. Rank subadditivity gives a uniform bound on $\operatorname{rank}(k-I)$ for $k\in K$. Proposition 2 then gives a finite-dimensional span of the ranges of $k-I$ on $Z$. This span contains all of $AY$: for $l\in L$ and $y\in Y$, use the finite cyclic group $F=\langle l\rangle$, to obtain $(l-I)y=(l-I)p_Fy$ with $p_Fy\in Z$. This contradicts the assumption that $Z=\overline{AY}$ is infinite-dimensional.

Thus $Z$ is finite-dimensional. Every displacement under $G$ has range in $E_0\oplus Z$, so $F_G$ is finite-dimensional and $X=F_G\oplus H_G$ by the finite-stage construction. Both summands are invariant under $\mathbb{T}G$, and every $\lambda g\in\mathbb{T}G$ acts by $\lambda I$ on $H_G$. This proves Theorem 1. In finite dimension one can simply take the whole space as the finite-dimensional summand.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check the references, and prepare the manuscript.

## References

V. Ferenczi and C. Rosendal, [On isometry groups and maximal symmetry](https://doi.org/10.1215/00127094-2322898), Duke Math. J. **162** (2013), 1771–1831. Conjecture 8.1 and Problem 8.10 first appeared in [arXiv:1106.5020v1](https://arxiv.org/abs/1106.5020v1) (2011).

F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, [On Mazur rotations problem and its multidimensional versions](https://arxiv.org/pdf/2012.08344v1#page=46), São Paulo J. Math. Sci. **16** (2022), 406–458; first preprint 2020.

W. T. Gowers and B. Maurey, [The unconditional basic sequence problem](https://arxiv.org/pdf/math/9205204#page=23), J. Amer. Math. Soc. **6** (1993), 851–874.

B. A. F. Wehrfritz, [Locally finite finitary skew linear groups](https://academic.oup.com/plms/article-abstract/83/1/71/1497755), Proc. London Math. Soc. **83** (2001), 71–92.
