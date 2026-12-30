# Spaces of minimal higher topological complexity (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A connected CW complex of finite type has reduced sequential topological complexity $\operatorname{TC}_n(X)=n-1$, for some $n\ge2$, if and only if it is homotopy equivalent to an odd-dimensional sphere. This answers Rudyak's 2021 question and the remaining infinite-cyclic case identified in 2024. The decisive step is a twisted cup product built from the first nonzero homology of the universal cover. The augmentation extension and the separated Laurent-polynomial filtration force this product to be nonzero unless that cover is contractible.

## The original question

The reduced invariant $\operatorname{TC}_n(X)$ is the least integer $m$ such that $X^n$ is covered by $m+1$ open sets on each of which the path evaluation fibration has a section, with the path evaluated at $0,1/(n-1),\dots,1$. For odd-dimensional spheres it equals $n-1$. Grant, Lupton and Oprea proved the converse when $n=2$ and in several classes of spaces for general $n$ (Grant–Lupton–Oprea 2013). Rudyak asked:

> Does the equality $\operatorname{TC}_n(X)=n-1$, $n>2$ imply that $X$ is homotopy equivalent to $S^{2k-1}$?
>
> — Rudyak, [Open Question 10.6, p. 43 (2021)](https://tcms.org.ge/Journals/ASETMJ/Special%20issue/7/PDF/tmj_Sp7_Nadiradze_3.pdf#page=13).

The 2024 preprint (Rudyak 2024, Theorem 1.2) reduces the question to the case of an integral homology circle with fundamental group $\mathbb Z$, and expressly leaves that case open. We prove the complete classification, including that remaining case.

## Theorem

**Theorem.** Let $X$ be a path-connected CW complex having finitely many cells in each dimension and let $n\ge2$. Then
$$
\operatorname{TC}_n(X)=n-1
\quad\Longleftrightarrow\quad
X\simeq S^{2r+1}\text{ for some }r\ge0.
$$
Only the forward implication for $n>2$ is the historical question. The converse is known (Basabe–González–Rudyak–Tamaki 2014, R21).

## 1. Ordinary homology

Write $\operatorname{cat}$ for reduced Lusternik–Schnirelmann category: $\operatorname{cat}(Y)$ is the least $m$ for which $Y$ admits a cover by $m+1$ open subsets whose inclusions into $Y$ are nullhomotopic. We use three standard inequalities (Rudyak 2021, BGRT). First, $\operatorname{cat}(X^{n-1})\le\operatorname{TC}_n(X)$, by restricting a motion planner to tuples whose first coordinate is fixed. Second, a nonzero product of $q$ positive-degree cohomology classes, possibly with different local coefficients, implies $\operatorname{cat}(Y)\ge q$. Third, a nonzero product of $q$ positive-degree classes on $X^n$ that individually pull back to zero under the diagonal implies $\operatorname{TC}_n(X)\ge q$. These cup-length bounds follow by lifting the classes to relative cohomology for the categorical or local-section open sets and taking their product. Coefficient systems are tensored in the indicated order.

Suppose $\operatorname{TC}_n(X)=n-1$. By (Grant–Lupton–Oprea 2013, Proposition 2.2), a nontrivial torsion element of $\pi_1(X)$ would imply $\operatorname{cat}(X^{n-1})\ge2(n-1)$. Thus $\pi_1(X)$ is torsion-free.

For a field $F$, every product of two positive-degree classes on $X$ is zero: otherwise its external product over all $n-1$ factors gives cup-length at least $2(n-1)$, a contradiction. If $a,b$ are independent homogeneous positive-degree classes on $X$, let $a_i,b_i$ be their pullbacks to the $i$-th factor. The product
$$
(b_1-b_2)\prod_{i=2}^{n}(a_1-a_i)
$$
of $n$ diagonal zero divisors is nonzero. Indeed, in the field Künneth decomposition its component along $b\otimes a\otimes\cdots\otimes a$ is $\pm1$, arising only from the choice $b_1$ and every $-a_i$; terms with two positive factors in the same slot vanish. This contradicts minimal complexity. Hence $\dim_F H^{>0}(X;F)\le1$ for every field $F$.

Finite generation of integral homology now excludes all positive-degree torsion: a cyclic $p$-primary summand in $H_j(X;\mathbb Z)$ would give nonzero mod-$p$ cohomology in degrees $j$ and $j+1$ by the universal coefficient theorem. Rational cohomology allows at most one positive-degree free generator. If the resulting integral homology sphere had even dimension $d$, its rational generator $a$ would yield
$$
(a_1-a_2)^2\prod_{i=3}^{n}(a_1-a_i)
=\pm 2a_1\cdots a_n\ne0,
$$
again a contradiction. Thus $X$ is acyclic or an odd-dimensional integral homology sphere. This recovers the part of (Grant–Lupton–Oprea 2013, Theorem 3.4) needed here (see the correction (Arora 2019)).

## 2. The augmentation class and amplification

Let $\pi=\pi_1(X)$, $\Lambda=\mathbb Z[\pi]$, $\epsilon:\Lambda\to\mathbb Z$ be the augmentation, and $I=\ker\epsilon$. The Berstein–Schwarz class $\beta\in H^1(X;I)$ is the connecting image of $1$ in the augmentation sequence. With left modules it is represented by the crossed homomorphism $g\mapsto g-1$. All tensors are over $\mathbb Z$ with diagonal group action.

For any $\Lambda$-module $M$, tensoring the augmentation sequence with $M$ gives an exact sequence
$$
0\longrightarrow I\otimes M\longrightarrow
\Lambda\otimes M\xrightarrow{\epsilon\otimes1}M
\longrightarrow0. \tag{1}
$$
This remains exact even if $M$ has abelian torsion, since the original sequence splits over $\mathbb Z$. The cohomology connecting map satisfies
$$
\delta_M(v)=\beta\smile v. \tag{2}
$$
To verify this directly, lift the constant degree-zero cocycle $1$ to a local $\Lambda$-valued cochain $s$. If $v$ is a cocycle with coefficients in $M$, then $s\smile v$ lifts $v$, and its coboundary $ds\smile v$ represents (2). The map $g\otimes a\mapsto g\otimes g^{-1}a$ identifies the diagonal action on $\Lambda\otimes M$ with the action on the first factor only. In particular $\Lambda\otimes I$ is a free $\Lambda$-module, since $I$ has abelian basis $\{g-1:g\in\pi,\ g\ne1\}$. These are standard augmentation constructions (Dranishnikov–Rudyak 2009).

We next show how a single nonzero twisted product on $X$ gives an obstruction for every $n$. Suppose $g\in\pi$ has infinite order, represented by a loop $\ell:S^1\to X$. Choose representatives $r$ for the orbits under left multiplication by $\langle g\rangle$, including $r=1$ for that subgroup. Define the additive map $F:\Lambda\to\mathbb Z$ on basis elements by $F(g^jr)=j$. For $u\in I$, $F(gu)=F(u)+\epsilon(u)=F(u)$. Consequently $\phi=F|_I$ is $\langle g\rangle$-equivariant for the trivial action on $\mathbb Z$, and $\phi(g-1)=1$. Pulling $\beta$ back to $S^1$ and applying $\phi$ gives its integral degree-one generator $u_0$.

For any nonzero class $\alpha\in H^q(X;L)$ with local coefficients and any $j\ge0$, the external product
$$
\alpha\mathbin{\times}\underbrace{\beta\mathbin{\times}\cdots
\mathbin{\times}\beta}_{j}
\quad\text{on }X^{j+1}
\tag{3}
$$
is nonzero. Pull it back along $\operatorname{id}_X\times\ell^j$ and apply $\phi$ to the last $j$ coefficient factors. The image is $\alpha\times u_0^{\times j}$ on $X\times(S^1)^j$, with coefficients pulled back solely from $X$. Taking its slant product with the integral fundamental class of the torus recovers $\pm\alpha$. The argument uses no torsion-free assumption on $L$.

In particular, if $\alpha$ is a nonzero product of two positive-degree classes on $X$, (3) with $j=n-2$ gives $\operatorname{cat}(X^{n-1})\ge n$. Therefore all such two-factor products vanish under our minimal-complexity hypothesis whenever $\pi$ is nontrivial and torsion-free.

## 3. The fundamental group

If $\pi$ is trivial, Section 1 and the Hurewicz and Whitehead theorems give either a contractible space (excluded by the complexity) or an odd-dimensional homotopy sphere.

Otherwise $\pi$ contains an element of infinite order. Section 2 gives $\beta^2=0$. By (1)–(2) with $M=I$, $\beta$ lifts to a class in $H^1(X;\Lambda\otimes I)$. Degree-one cohomology with local coefficients is group cohomology in this degree because the universal cover is simply connected. Choose a crossed homomorphism $c:\pi\to\Lambda\otimes I$ representing the lift. Its projection differs from $g\mapsto g-1$ by a principal crossed homomorphism; lifting its defining element of $I$ and subtracting the corresponding principal crossed homomorphism from $c$, we arrange
$$
(\epsilon\otimes1)c(g)=g-1.
$$
Define the additive map $s:I\to\Lambda\otimes I$ by $s(g-1)=c(g)$ on the abelian basis. It is $\Lambda$-linear, since
$$
s(h(g-1))=c(hg)-c(h)=hc(g).
$$
It therefore splits the surjection in (1). Thus $I$ is projective, and the original augmentation sequence is a projective resolution of $\mathbb Z$ of length at most one. By the Stallings–Swan theorem (Stallings 1968, Swan), $\pi$ is free. A nontrivial free group has nonzero free abelianization. Section 1 then forces $H_1(X;\mathbb Z)=\mathbb Z$ and all higher homology to vanish, so $\pi\cong\mathbb Z$. This recovers the earlier fundamental-group reduction without using differences of classes with incompatible pulled-back local systems.

## 4. The remaining homology circle

Suppose now that $X$ is an integral homology circle and $\pi=\langle t\rangle\cong\mathbb Z$. If its universal cover $\widetilde X$ is contractible, then $X$ is a $K(\mathbb Z,1)$, hence $X\simeq S^1$. Otherwise let $k\ge2$ be the first degree with
$$
A=H_k(\widetilde X;\mathbb Z)\ne0.
$$
Such a degree exists by the simply connected homology Whitehead theorem. Let $C_*$ be the cellular complex of $\widetilde X$, free over $\Lambda=\mathbb Z[t,t^{-1}]$. Multiplication by $t-1$ gives the exact sequence of chain complexes
$$
0\longrightarrow C_*\xrightarrow{t-1} C_*
\longrightarrow C_*(X;\mathbb Z)\longrightarrow0.
$$
The last map takes coinvariants. Since $H_k(X;\mathbb Z)=0$, its homology sequence implies
$$
(t-1)A=A. \tag{4}
$$

There is a class $v\in H^k(X;A)$ inducing the identity on the $k$-th homology of the cover. Here is a cellular construction. Collapse a maximal tree to arrange that $X$ has one vertex. Write $Z_i=\ker d_i$ and $B_i=\operatorname{im}d_{i+1}$. Then $B_0=(t-1)\Lambda$ is free. Since the cover has zero homology in degrees $1,\dots,k-1$, the sequences
$$
0\longrightarrow B_i\longrightarrow C_i
\longrightarrow B_{i-1}\longrightarrow0,\quad 1\le i<k,
$$
split successively, starting with the projective $B_0$. Thus $B_{k-1}$ is projective and
$$
0\longrightarrow A\longrightarrow C_k/B_k
\longrightarrow B_{k-1}\longrightarrow0
$$
splits. The projection $C_k/B_k\to A$ equal to the identity on $A$, composed with $C_k\to C_k/B_k$, is the required cocycle.

We claim that $\beta\smile v\ne0$. Otherwise (1)–(2) with $M=A$ lift $v$ to a class in $H^k(X;\Lambda\otimes A)$. Restricting a cellular representative of that lift to cycles and passing to homology gives a $\Lambda$-linear map
$$
\sigma:A\longrightarrow\Lambda\otimes A,\qquad
(\epsilon\otimes1)\sigma=\operatorname{id}_A.
$$
The equality holds because coboundaries vanish on cycles.

After untwisting the diagonal action as in Section 2, elements of $\Lambda\otimes A$ are finitely supported Laurent polynomials with coefficients in $A$, and $t$ shifts the exponents. A nonzero polynomial with least and greatest nonzero exponents $p$ and $q$ has support width $q-p$. Multiplication by $t-1$ increases this width by exactly one: the endpoint coefficients are the negative of the old first coefficient and the old last coefficient. They are nonzero even when $A$ has torsion. Consequently
$$
\bigcap_{m\ge1}(t-1)^m(\Lambda\otimes A)=0.
\tag{5}
$$
But (4) and equivariance imply $\sigma(A)\subseteq(t-1)^m(\Lambda\otimes A)$ for every $m\ge1$. By (5), $\sigma=0$, contradicting the fact that it is a section and $A\ne0$.

We have thus produced a nonzero two-factor product $\beta\smile v$ on $X$. By (3), this forces $\operatorname{cat}(X^{n-1})\ge n$, contradicting $\operatorname{TC}_n(X)=n-1$. The cover is contractible and $X\simeq S^1$. Together with Section 3 and the known odd-sphere formula, this proves the theorem.

## Related Work

The classification for ordinary topological complexity, the simply connected, nilpotent and co-$H$ cases, the torsion exclusion and the homology reduction are due to Grant–Lupton–Oprea (Grant–Lupton–Oprea 2013, Proposition 2.2, Theorem 3.4 and Corollary 3.5); Arora (Arora 2019) corrects an oversight in their Lemma 3.3 without changing the conclusion. Rudyak (Rudyak 2021, Question 10.6) posed the full sequential question in 2021. His 2024 preprint (Rudyak 2024, Theorems 1.2 and 5.6) explicitly leaves the integral homology-circle case with fundamental group $\mathbb Z$ unresolved. The homology-circle obstruction in Section 4 supplies that missing implication. The sphere formula and standard complexity estimates are from (Basabe–González–Rudyak–Tamaki 2014, R21).

The augmentation identity and induced-module freeness are classical antecedents of the group-theoretic part; see Dranishnikov–Rudyak (Dranishnikov–Rudyak 2009, Proposition 3.1, Corollary 3.2, Lemma 3.3, Theorem 3.4 and Corollary 3.5), as well as their application in Theorem 4.2. The new use of these identities here is to take the first nonzero universal-cover homology module as coefficients, lift its identity map and obstruct the lift by the separated Laurent filtration. The Stallings–Swan freeness theorem is an input.

A closely related earlier method concerns knot and boundary-link complements. Komatsu (Komatsu 1992, Proposition 2, Lemma 2.2 and Assertions 2.3–2.4, pp. 330–332) uses finite cyclic covers, a cap-product identity attributed to Matumoto (Matumoto 1990, Assertion 1), and the finite-dimensionality observation of Milnor (Milnor 1968, Assertion 5) for modules over a finite-field Laurent ring. Those results are in the knot-complement setting; they do not state the arbitrary finite-type CW classification. Matumoto's original 1990 article could not be inspected in full; the specific attribution here follows Komatsu's explicit citation. Our argument instead uses the integral augmentation extension directly, without finite cyclic covers or field reduction.

Other recent work concerns sequential canonical classes of aspherical spaces (Espinosa Baro et al. 2025), nonmaximal complexity of closed manifolds with abelian fundamental group (Cadavid-Aguilar et al. 2026, Theorems A–C), intertwining complexity (Jauhari 2024, Remark 4.9), and lower bounds for ordinary complexity of random simplicial complexes (Barmak–Farber 2026, Lemma 17). These results do not give the general minimal higher-complexity classification. No exact earlier general resolution was identified in the literature examined.

## AI Usage

OpenAI Dot developed the argument and prepared the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot review checked the exact historical statements, all local-coefficient and module arguments, and the relationship to the earlier and recent literature.

## References

- Yu. B. Rudyak. [On Schwarz genus, Lusternik–Schnirelmann category, and topological complexity](https://tcms.org.ge/Journals/ASETMJ/Special%20issue/7/PDF/tmj_Sp7_Nadiradze_3.pdf). Tbilisi Mathematical Journal, Special Issue 7, pp. 31–48 (2021).
- Yuli B. Rudyak. [On spaces of minimal higher topological complexity](https://arxiv.org/abs/2402.07364v4). arXiv:2402.07364v4 (2024).
- Mark Grant, Gregory Lupton and John Oprea. [Spaces of topological complexity one](https://doi.org/10.4310/HHA.2013.v15.n2.a4). Homology, Homotopy and Applications 15(2), pp. 73–81 (2013). [arXiv:1207.4725](https://arxiv.org/abs/1207.4725).
- Ramandeep Singh Arora. [A note on “Spaces of Topological Complexity One”](https://arxiv.org/abs/1904.06636v3). arXiv:1904.06636v3 (2019).
- Ibai Basabe, Jesús González, Yuli B. Rudyak and Dai Tamaki. [Higher topological complexity and its symmetrization](https://doi.org/10.2140/agt.2014.14.2103). Algebraic & Geometric Topology 14, pp. 2103–2124 (2014).
- Alexander N. Dranishnikov and Yuli B. Rudyak. [On the Berstein–Švarc theorem in dimension 2](https://doi.org/10.1017/S0305004108001904). Mathematical Proceedings of the Cambridge Philosophical Society 146(2), pp. 407–413 (2009).
- John R. Stallings. [Groups of dimension 1 are locally free](https://doi.org/10.1090/S0002-9904-1968-11955-X). Bulletin of the American Mathematical Society 74, pp. 361–364 (1968).
- Richard G. Swan. [Groups of cohomological dimension one](https://doi.org/10.1016/0021-8693(69)90030-1). Journal of Algebra 12, pp. 585–610 (1969).
- Kazushi Komatsu. [A boundary link is trivial if the Lusternik–Schnirelmann category of its complement is one](https://doi.org/10.18910/11149). Osaka Journal of Mathematics 29(2), pp. 329–337 (1992).
- Takao Matumoto. Lusternik–Schnirelmann category and knot complement. Journal of the Faculty of Science, University of Tokyo, Section IA, Mathematics 37(1), pp. 103–107 (1990).
- John W. Milnor. Infinite cyclic coverings. Conference on the Topology of Manifolds, ed. J. G. Hocking, Prindle, Weber & Schmidt, Boston, pp. 115–133 (1968).
- Arturo Espinosa Baro, Michael Farber, Stephan Mescher and John Oprea. [Sequential topological complexity of aspherical spaces and sectional categories of subgroup inclusions](https://doi.org/10.1007/s00208-024-03033-1). Mathematische Annalen 391(3), pp. 4555–4605 (2025).
- N. Cadavid-Aguilar, D. Cohen, J. González, S. Hughes and L. Vandembroucq. [On the higher topological complexity of manifolds with abelian fundamental group](https://doi.org/10.1007/s41468-026-00231-5). Journal of Applied and Computational Topology 10, article 4 (2026).
- Ekansh Jauhari. [Intertwining category and complexity](https://arxiv.org/abs/2406.12265). arXiv:2406.12265 (2024).
- Jonathan Ariel Barmak and Michael Farber. [Topology of medial regime random simplicial complexes](https://arxiv.org/abs/2608.07969). arXiv:2608.07969 (2026).
