# Strongly discrete perturbation groups and $c_0$ (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

## Abstract

A real or complex Banach space admits an infinite bounded group of finite-rank perturbations of the identity that is discrete in the strong operator topology if and only if it contains an isomorphic copy of $c_0$. The characterization is unchanged if finite-rank perturbations are replaced by compact perturbations. In particular, on a reflexive space every such group is finite, answering a question of Antunes, Ferenczi, Grivaux and Rosendal.

A group is *strongly discrete* if it is discrete in the strong operator topology, the topology of pointwise norm convergence. A linear automorphism $g$ is *finitary* if $g-I$ has finite rank. Antunes, Ferenczi, Grivaux and Rosendal asked whether a reflexive space can admit an infinite bounded strongly discrete group of finitary automorphisms ([Question 8.4](https://arxiv.org/pdf/1711.03482v1#page=15)). Their question also appears in [Problem 5.6](https://arxiv.org/pdf/2012.08344v1#page=45) and [Question 5.1](https://www.degruyterbrill.com/document/doi/10.1515/conop-2022-0125/pdf#page=15). We give a characterization on arbitrary Banach spaces.

**Theorem 1.** *For a real or complex Banach space $X$, the following are equivalent:*

1.  *$X$ contains an isomorphic copy of $c_0$.*

2.  *$X$ admits an infinite bounded strongly discrete group of finitary automorphisms.*

3.  *$X$ admits an infinite bounded strongly discrete group of automorphisms $g$ such that $g-I$ is compact.*

A reflexive space does not contain $c_0$, so this answers the existence question negatively and also gives finite orbits in the setting of [Problem 5.7](https://arxiv.org/pdf/2012.08344v1#page=45). The sign changes on the space $c$ of convergent sequences were already used in [Proposition 4.3](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=11) and described for this question in [Section 5.4](https://www.degruyterbrill.com/document/doi/10.1515/conop-2022-0125/pdf#page=15); we extend this construction to any ambient space containing $c_0$.

## Finite subgroups and the moved subspace

Let $G$ be a bounded strongly discrete group of finitary automorphisms. Replace the norm by $\sup_{g\in G}\|gx\|$ to make the action isometric. This equivalent norm does not affect reflexivity or the strong operator topology. For a finite set $S\subseteq G$, put

$$
B=\bigcap_{s\in S}\ker(s-I),\qquad D=\sum_{s\in S}(s-I)X.
$$

The group $\langle S\rangle$ fixes $B$ pointwise and has all displacement ranges in $D$, by the identities for the difference of a product or inverse from $I$. If $U$ is a finite-dimensional complement of $B$, the finite-dimensional space $U+D$ is invariant. Restriction to $U+D$ puts the group in a compact isometry group, and convergence there implies operator-norm convergence on $X=U\oplus B$. Thus $\langle S\rangle$ is norm precompact, as in [Lemmas 3.7–3.8](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=19). Strong discreteness isolates $I$ in operator norm, and the isometric action then gives a uniform lower bound on the operator-norm distance between distinct elements. Consequently $\langle S\rangle$ is finite. In other words $G$ is locally finite.

For the algebraic argument, assume first that the field is $\mathbb C$. Let $A=\operatorname{span}_{\mathbb C}\{g-I:g\in G\}$, an algebra, and let $Y=\overline{AX}$, where $AX$ denotes the algebraic span of ranges of elements of $A$. For each finite subgroup $F$ set $p_F=I-|F|^{-1}\sum_{g\in F}g$.

We next describe the vectors in $AX$. The algebra $A_F=\operatorname{span}\{g-I:g\in F\}$ has unit $p_F$; it acts on the finite-dimensional range of $p_F$ and vanishes on its kernel. Average an inner product on this range over $F$. Then

$$
\left(\sum_j c_j(g_j-I)\right)^*=\sum_j\overline{c_j}(g_j^{-1}-I)
$$

gives its Hilbert adjoint, extended by zero on the fixed complement. Every finite collection of group elements lies in a common finite subgroup, so this defines an involution on $A$. Each self-adjoint projection in $A$ splits into finitely many minimal ones by rank descent. If $e$ is a minimal projection and $a=ae\ne0$, then $a^*a=\lambda e$ for some $\lambda>0$. Indeed the positive nonzero operator on $eX$ is in a finite stage, and distinct eigenvalues would give a proper spectral subprojection in $eAe$ by polynomial calculus with unit $e$.

For a nonzero $v\in eX$, the module $Av$ is algebraically irreducible: $v=ev$, and if $w=av\ne0$ we can arrange $a=ae$ and get $a^*w=\lambda v$. It is invariant and algebraically irreducible under $G$ too, since $ga=a+(g-I)a$ and every $G$-invariant linear subspace is $A$-invariant. Each vector in $AX$ lies in $p_FX$ for a finite subgroup $F$, and decomposition of $p_F$ into minimal projections expresses the vector as a finite sum of vectors in modules of the form $Av$.

## Finite supports on infinite-dimensional modules

Let $V$ be an infinite-dimensional algebraically irreducible module from the preceding section, with faithful image $\Gamma$ of $G$ on $V$. It is a locally finite group of finitary linear automorphisms of the underlying vector space. Its image is infinite, since the linear span of a single orbit under a finite group is finite-dimensional. We associate to it a transitive action on an infinite set $I$.

If the action on $V$ is *imprimitive*, there is a nontrivial algebraic direct sum $V=\bigoplus_{i\in I}V_i$ of nonzero blocks transitively permuted by $\Gamma$. Each moved block is finite-dimensional since $g-I$ is injective on it; transitivity now makes all blocks finite-dimensional, so $I$ is infinite. Each $g-I$ has range in a sum of finitely many blocks, by taking the union of the supports of a basis of its range. Outside those indices, the $i$-component of $(g-I)V_i$ vanishes, forcing $g$ to fix $V_i$ pointwise. The support of $g$, defined as the blocks on which it acts nonidentically, is therefore finite, nonempty if $g\ne I$, and satisfies $\operatorname{supp}(kgk^{-1})=k\operatorname{supp}(g)$. A vector has finite block support and is fixed by each element with disjoint support.

If the action on $V$ is *primitive*, meaning algebraically irreducible with no such decomposition, the characteristic-zero classification ([Wehrfritz (2001)](https://academic.oup.com/plms/article-abstract/83/1/71/1497755)) identifies $\Gamma$ with a finitary alternating or symmetric group on an infinite set $I$. We use the permutation support in this action, without assuming that $V$ is the natural permutation module. The span of all $(h-I)V$ with $h\in\operatorname{Alt}_{\mathrm{fin}}(I)$ is a nonzero $\Gamma$-invariant subspace, so equals $V$. If $h$ is even, the finitary alternating group on $I\setminus\operatorname{supp}(h)$ commutes with $h$ and hence acts on the finite-dimensional space $(h-I)V$. This action is trivial: the infinite finitary alternating group is simple by simplicity of finite alternating groups on sufficiently large finite subsets, and has no faithful finite-dimensional complex representation. Indeed, it contains elementary abelian $2$-groups of arbitrary rank, and such a subgroup has rank at most $d$ if it admits a faithful $d$-dimensional complex representation, by simultaneous diagonalization. Now express any $v\in V$ as a finite sum of vectors $(h-I)u$ with $h$ even. Every even element with support disjoint from the union of these finitely many supports fixes $v$.

## Approximation on the moved subspace

**Lemma 2.** *Let an infinite bounded locally finite group $G$ act by finitary automorphisms on a real or complex Banach space $X$, and let $Y$ be the closed span of all $(g-I)X$. For any finite set of vectors in $Y$, a nonidentity element of $G$ can approximate $I$ on them arbitrarily closely.*

*Proof.* It suffices to prove this for the isometric norm and for vectors in $AX$, since $G$ is uniformly bounded. Work over $\mathbb C$ first. Take a finite collection of test vectors in $AX$ and express them as sums from finitely many of the modules described above. In each infinite-dimensional module $V_i$ let $I_i$ be the corresponding infinite transitive set and $R_i$ the union of the finite supports of the vectors to be fixed in $V_i$. These are their block supports in an imprimitive module and the finite sets from the preceding paragraph in a primitive one.

If there is at least one infinite-dimensional module in the list, designate one as $V_1$. Intersect the kernels of the sign homomorphisms from each primitive image in the list, taking the sign to be trivial for alternating images. The resulting subgroup has finite index in $G$; its image on $V_1$ has finite index in the infinite image of $G$ there. Choose $f$ in that subgroup with nonidentity image on $V_1$. Let $S_i$ be the finite support of its image on $I_i$.

For any finite enlargements $R_i'\supseteq R_i$, one can find $k\in G$ with $kS_i\cap R_i'=\varnothing$ for all $i$. Indeed, for each pair $(i,s)$ with $s\in S_i$ and $R_i'\ne\varnothing$, transitivity gives infinitely many images of $s$. If there are $C>0$ such pairs, use local finiteness to put enough group elements in a single finite subgroup to give more than $C|R_i'|$ images for each pair. A uniform element of the subgroup sends $s$ into $R_i'$ with probability less than $1/C$, and a union bound proves the assertion. If there are no such pairs, the conditions are empty. The conjugate $kfk^{-1}$ is even in each primitive image and has support $kS_i$ on $I_i$. It therefore fixes all the chosen vectors in infinite-dimensional modules. By enlarging $R'_1$ at each step to include previous supports on $I_1$, we obtain a sequence of pairwise distinct conjugates with this property: their supports on $I_1$ are disjoint and nonempty. If there are no infinite-dimensional modules in the list, take any sequence of distinct group elements.

The restrictions of this sequence to the finitely many finite-dimensional modules lie in a product of compact isometry groups. Select a subsequence with convergent restrictions. The differences $g_j^{-1}g_{j+1}$ between successive terms of that subsequence are nonidentity, converge to $I$ on the finite-dimensional modules, and fix the selected vectors on all the infinite-dimensional modules. They hence approximate $I$ on the original finite collection in $AX$.

Uniform boundedness gives approximation on $Y$ as well. For a real space, apply the same algebraic argument to its complexification. The complexified group is still faithful, bounded, locally finite and finitary, and its moved subspace contains the original real $Y$. Its nonidentity approximants on real test vectors therefore give the required real approximants. ◻

## Producing a copy of $c_0$

**Lemma 3.** *Suppose an infinite bounded group $G$ is strongly discrete on $X$, and for each finite set of vectors in the closed span of all $(g-I)X$ some nonidentity element approximates $I$ arbitrarily closely on those vectors. Then $X$ contains a copy of $c_0$.*

*Proof.* Renorm to make the action isometric. Strong discreteness yields $x_1,\ldots,x_m$ and $\varepsilon>0$ such that $\max_i\|(g-I)x_i\|\ge\varepsilon$ for every $g\ne I$. Choose $g_n\ne I$ successively so that

$$
\|(g_n-I)y_{ij}\|\le 2^{-n}\quad
(1\le i\le m,\ j<n),\qquad y_{ij}=(g_j-I)x_i .
$$

This is possible because the $y_{ij}$ are in the moved span. For a finite set $F=\{n_1<\cdots<n_k\}$, expansion of the product in decreasing index order gives

$$
(g_{n_k}\cdots g_{n_1}-I)x_i
=\sum_{j=1}^k g_{n_k}\cdots g_{n_{j+1}} y_{i,n_j}.
$$

Each left prefix changes $y_{i,n_j}$ by at most $\sum_{n\in F,\ n>n_j}2^{-n}$, by telescoping and the isometric bound. Consequently

$$
\left\|\sum_{n\in F}y_{in}\right\|
\le 2\|x_i\|+\sum_{n=1}^{\infty}(n-1)2^{-n}.
$$

Thus $\sum_n y_{in}$ is weakly unconditionally Cauchy for each $i$: applying a functional and separating the positive and negative parts of its real and imaginary components proves absolute scalar summability from the finite-subsums bound. For some fixed $i$ infinitely many $y_{in}$ have norm at least $\varepsilon$, so this series is not unconditionally convergent. By the Bessaga–Pełczyński theorem ([Theorem 5](https://matwbn.icm.edu.pl/ksiazki/sm/sm17/sm17110.pdf)) this gives a copy of $c_0$. Indeed, in either field a basic subsequence of the seminormalized weakly null terms gives a lower $c_0$ estimate by its basis projections and an upper estimate by the subsum bound, extending from real coefficients in $[0,1]$ by convexity and then splitting real and imaginary parts. ◻

A finitary group satisfying condition (2) is locally finite by Section 1. Lemmas 2 and 3 prove $(2)\Rightarrow(1)$.

## Compact perturbations

Assume $X$ has no copy of $c_0$, and let $G$ be a bounded strongly discrete group of compact perturbations. We show each element has finite order. Suppose $T$ has infinite order and write $Y_T=\overline{(T-I)X}$. All displacement ranges of the cyclic group are contained in $Y_T$ by factorization of $T^n-I$, also for negative $n$. For every $x\in X$ the two-sided orbit of $(T-I)x$ is relatively compact: it consists of $(T-I)T^n x$, $n\in\mathbb Z$, where $T-I$ is compact and the powers are bounded. By uniform boundedness, every vector in $Y_T$ has relatively compact orbit.

For any finite tests in $Y_T$, two distinct powers of $T$ can be made arbitrarily close on all tests by total boundedness of the product of their orbits. Applying an inverse power gives nonidentity powers arbitrarily close to $I$ on those tests. Lemma 3 applied to $\langle T\rangle$ forces $c_0$, a contradiction. This is related to the almost-periodic difference problem studied by Basit ([Basit (1971)](https://www.mathnet.ru/eng/mzm9671)) and Farkas ([Corollary 9](https://arxiv.org/pdf/1301.6250#page=6)); our argument only uses Lemma 3.

If $T$ has finite order, its minimal polynomial divides $t^n-1$ for some $n$, with simple roots. Over $\mathbb C$, the nontrivial eigenspaces are finite-dimensional because $T-I$ is compact. Thus $T-I$ has finite rank; over $\mathbb R$, this last conclusion follows by complexifying the finite-order operator. Every element of $G$ is therefore finitary. The implication already proved implies that $G$ is finite. This proves $(3)\Rightarrow(1)$.

## The converse on any ambient space

Suppose $X$ contains a copy of $c_0$. Since $c\cong c_0$, there is an isomorphism $U$ from the space $c$ of convergent sequences onto a closed subspace of $X$. Write $u_j=Ue_j$. Extend each coordinate form $e_j^*U^{-1}$ on the subspace to $\phi_j\in X^*$ by Hahn–Banach, with $\|\phi_j\|\le\|U^{-1}\|$. For a finite set $F\subset\mathbb N$ define

$$
T_F=I-2\sum_{j\in F}u_j\otimes\phi_j .
$$

Biorthogonality gives $T_FT_H=T_{F\mathbin{\triangle}H}$, so these are invertible and form an infinite group. The supremum norm on $c$ gives

$$
\|T_F-I\|\le 2\|U\|\|U^{-1}\|
$$

uniformly in $F$. For $x=U(1,1,\ldots)$, every $\phi_j(x)=1$; if $F\ne\varnothing$, then $\|(T_F-I)x\|\ge 2/\|U^{-1}\|$. Hence the group is strongly discrete and finitary. No projection onto the copy of $c_0$ is needed. This proves $(1)\Rightarrow(2)$, and $(2)\Rightarrow(3)$ is immediate.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check the references, and prepare the manuscript.

## References

L. Antunes, V. Ferenczi, S. Grivaux and C. Rosendal, [Light groups of isomorphisms of Banach spaces and invariant LUR renormings](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=24), Pacific J. Math. **301** (2019), 31–54. Question 8.4 first appeared in [arXiv:1711.03482v1](https://arxiv.org/pdf/1711.03482v1#page=15) (2017).

F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, [On Mazur rotations problem and its multidimensional versions](https://arxiv.org/pdf/2012.08344v1#page=45), São Paulo J. Math. Sci. **16** (2022), 406–458; first preprint 2020.

L. Antunes and K. Beanland, [Surjective isometries on Banach sequence spaces: A survey](https://doi.org/10.1515/conop-2022-0125), Concr. Oper. **9** (2022), 19–40.

V. Ferenczi and C. Rosendal, [On isometry groups and maximal symmetry](https://doi.org/10.1215/00127094-2322898), Duke Math. J. **162** (2013), 1771–1831.

B. A. F. Wehrfritz, [Locally finite finitary skew linear groups](https://academic.oup.com/plms/article-abstract/83/1/71/1497755), Proc. London Math. Soc. **83** (2001), 71–92.

C. Bessaga and A. Pełczyński, [On bases and unconditional convergence of series in Banach spaces](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/17/2/112315/on-bases-and-unconditional-convergence-of-series-in-banach-spaces), Studia Math. **17** (1958), 151–164.

B. Basit, [Generalization of two theorems of M. I. Kadets concerning the indefinite integral of abstract almost periodic functions](https://www.mathnet.ru/eng/mzm9671), Math. Notes **9** (1971), 181–186.

B. Farkas, [A Bohl–Bohr–Kadets type theorem characterizing Banach spaces not containing $c_0$](https://arxiv.org/abs/1301.6250), arXiv:1301.6250 (2013).
