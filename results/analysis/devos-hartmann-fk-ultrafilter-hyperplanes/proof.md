# Two FK-space conjectures refuted by ultrafilter hyperplanes (1978)

Note 1956. Alexey Kravatskiy. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

We prove that countably many proper closed complex codimension-one subalgebras of bounded sequences have a norm-dense union and nonmeager binary slices. This refutes the 1978 FK-space conjectures of DeVos and Hartmann and of DeVos alone. The bare refutations already follow from the Josefson–Nissenzweig theorem (1975) and the ultrafilter coideal result recorded by Bouziad (2022), respectively. We also show that for FK-spaces containing the finite sequences a binary slice with the Baire property is nonmeager precisely when the space contains every bounded sequence.

An FK-space is a vector subspace of the space of all sequences, carrying a complete metrizable locally convex vector topology with continuous coordinate maps. A BK-space is an FK-space whose topology is a Banach norm topology. Write $m=\ell^\infty$, $c$ for the convergent sequences, $c_0$ for null sequences, $c_{00}$ for the eventually zero sequences and $N_0=\{0,1\}^{\mathbb N}$. We use the supremum norm on $m$ and the product topology on $N_0$, not the supremum-norm topology.

DeVos and Hartmann [5, p. 338] conjectured that a countable collection of FK-spaces containing $c_{00}$, none containing $m$, cannot have a union norm dense in $m$. Their theorem on p. 333 concerns bounded summability domains of noncoercive matrices whose summability domains contain $c_{00}$; our counterexample does not contradict that restricted result. In a separate paper DeVos [4, p. 121] conjectured that an FK-space containing $c_{00}$ and a nonmeager subset of $N_0$ must contain $m$. The latter question was restated by Leonetti [7, §5, arXiv v1] and by Leonetti and Orhan [8, §2.2, preceding Corollary 2.12, arXiv v1], in the real sequence-space setting.

> Can a countable family of FK-spaces containing $c_{00}$, none containing $m$, have a union dense in $m$? Can such an individual space have a nonmeager binary slice?
>
> DeVos and Hartmann, [p. 338](https://msp.org/pjm/1978/74-2/pjm-v74-n2-p06-s.pdf#page=7) [5]; DeVos, [4, p. 121] (1978), paraphrased.

The same family of hyperplanes will answer both questions affirmatively. Requiring the binary slice to have the Baire property, however, restores the implication of the second conjecture.

**Theorem 1.** There is a countable family of proper norm-closed complex codimension-one subspaces of $m$, each a unital conjugation-invariant subalgebra containing $c$, whose union is norm dense in $m$. Each is a BK-space, and both its binary slice and the complement of that slice in $N_0$ are nonmeager. A proper real BK-space with a nonmeager binary slice is obtained by restriction to real sequences.

**Proof.** Partition the natural numbers into infinite pairwise disjoint sets $A_i$, for example using a bijection $\mathbb N^2\to\mathbb N$. Push a fixed free ultrafilter on $\mathbb N$ forward along a bijection from $\mathbb N$ to $A_i$ to get a free ultrafilter $\mathcal U_i$ containing $A_i$. For $x\in m$, set

$$
 \chi_i(x)=\lim_{\mathcal U_i}x_k.
$$

The ultralimit exists and is unique in the compact disk of radius $\|x\|_\infty$. Continuity of addition, multiplication, scalar multiplication and conjugation shows that the ultralimit commutes with these operations. Also $|\chi_i(x)|\leq\|x\|_\infty$, and each $\chi_i$ agrees with the ordinary limit on $c$, since the ultrafilters are free. The block indicators satisfy

$$
 \chi_i(\mathbf 1_{A_j})=\delta_{ij}.\tag{1}
$$

For $i<j$, let $F_{ij}=\ker(\chi_i-\chi_j)$. The difference of characters is a continuous linear functional taking value 1 at $\mathbf 1_{A_i}$, hence is surjective onto $\mathbb C$. Its kernel is proper and has codimension one. It is closed in $m$ and complete in the inherited supremum norm, which bounds every coordinate map. Thus $F_{ij}$, as an actual subspace of all complex sequences, is a BK-space. Agreement of the two characters is preserved by multiplication and conjugation, and they agree on the constant sequence 1 and on every sequence in $c$.

For any $x\in m$ and $\varepsilon>0$, compactness of the disk containing all $\chi_i(x)$ gives distinct indices $i<j$ such that $|\chi_j(x)-\chi_i(x)|<\varepsilon$, even if some of the values coincide. Set

$$
 y=x+(\chi_j(x)-\chi_i(x))\mathbf 1_{A_i}.
$$

The difference $\chi_i(y)-\chi_j(y)$ vanishes by (1), and
$\|y-x\|_\infty\leq|\chi_j(x)-\chi_i(x)|<\varepsilon$.
Since the pairs $i<j$ form a countable set, this proves the required norm density.

For a binary sequence $x$, each $\chi_i(x)$ is 0 or 1, since an ultrafilter contains one of the two sets on which $x$ has constant value. Moreover $x\mathbin{\mathrm{xor}}z=x+z-2xz$, so the restriction of $\chi_i$ is a homomorphism from the compact Cantor group under coordinatewise addition modulo 2 to $\mathbb Z/2\mathbb Z$. The binary slice of $F_{ij}$ is the kernel of the difference homomorphism. Translation by $\mathbf 1_{A_i}$ exchanges it with its complement, by (1). This translation is a homeomorphism of $N_0$. If either coset were meager, both would be meager, and their union would contradict the Baire category theorem. Both are therefore nonmeager.

For the real counterexample, take the real-valued members of $F_{ij}$. They form a closed real subspace, complete for the same norm and having continuous coordinates. The real indicator $\mathbf 1_{A_i}$ still lies outside it, and its binary slice is exactly the same nonmeager set.
$\square$

## The historical category convention
DeVos used the nonterminating binary expansion of numbers in $(0,1]$. The claim in [4, p. 121] that the two induced topologies coincide fails at dyadic endpoints: the nonterminating expansion of $1/2$ starts with 0, while expansions of values approaching it from above start with 1. We show that category, rather than topology, is preserved.

Let $Z\subseteq N_0$ be the eventually-zero sequences and

$$
 \beta(x)=\sum_{k=0}^\infty x_k2^{-k-1}.
$$

The map $\beta:N_0\to[0,1]$ is continuous by the uniform tail estimate and is onto by binary expansions. It is injective on $N_0\setminus Z$: at the first unequal digit the remainder of the smaller branch is at most the weight of that digit, while the larger branch has a positive tail. Positive dyadics are represented on this set by the trailing-ones choice, and all points in $(0,1]$ are represented. Every cylinder specifying the first $n$ digits has image containing the interior of a dyadic interval of length $2^{-n}$, since all remaining digits are free. Thus every nonempty open subset of $N_0$ has image with nonempty interior in $\mathbb R$.

The preimage of a nowhere dense $B\subseteq\mathbb R$ is nowhere dense: the closure of the preimage lies in $\beta^{-1}(\overline B)$, so a nonempty open subset of that closure would have image with interior contained in $\overline B$. Taking countable unions gives the same assertion for meager sets. Every singleton in $N_0$ is nowhere dense, since any cylinder contains sequences differing beyond the specified prefix. Consequently $Z$ is countable and meager.

Conversely, the image of a nowhere dense set $S\subseteq N_0$ is nowhere dense. The image of its closure is compact and thus contains the closure of $\beta(S)$. If that closure contained a nonempty open interval, its preimage would be nonempty and open and contained in

$$
 \overline S\ \cup\ \beta^{-1}(\beta(Z)).
$$

Indeed, outside the second set each binary value has a unique representative. Since $\beta(Z)$ is countable, its preimage is meager by the preceding argument. This contradicts Baire's theorem. By taking countable unions, for every $D\subseteq N_0$ we obtain

$$
 D\text{ is meager}\quad\Longleftrightarrow\quad
 \beta(D\setminus Z)\text{ is meager in }\mathbb R.\tag{2}
$$

For the reverse implication, take the preimage and add the meager set $Z$. Category in $(0,1]$ gives the same conclusion: meagerness relative to that interval implies meagerness in the open interval $(0,1)$, hence in $\mathbb R$ after adjoining at most the endpoint 1. Therefore the nonmeager slices of Theorem 1 are counterexamples in the literal historical convention as well.

If $\beta(D\setminus Z)$ has the Baire property in $\mathbb R$, pull back an open set agreeing with it outside a meager set. Outside $Z$, injectivity ensures the pulled-back set agrees with $D$ except on a meager preimage. Thus $D$ has the Baire property. The same implication holds starting from the relative Baire property in $(0,1]$, because the relative open set restricted to $(0,1)$ is open in $\mathbb R$ and the possible extra endpoint is negligible. No continuous inverse at positive dyadics is needed.

**Theorem 2.** Let $E$ be a complex FK-space containing $c_{00}$. Suppose $D=E\cap N_0$ has the Baire property. Then

$$
 D\text{ is nonmeager}\quad\Longleftrightarrow\quad m\subseteq E.
$$

The binary slices of the hyperplanes in Theorem 1 therefore lack the Baire property, also under the historical convention.

**Proof.** Suppose $D$ is nonmeager with the Baire property. The set $D$ is invariant under finite changes of the binary digits, since such a change adds a finite sequence. By the Baire property there is a nonempty open set $U$ agreeing with $D$ outside a meager exception. For every finite set of coordinates, flipping those coordinates is a homeomorphism. Outside the union of the translates of the exceptional set by these countably many flips, membership of $D$ agrees with membership of $U$ after every flip. Every $x\in N_0$ can be carried into $U$ by a finite flip because $U$ contains a cylinder. Invariance of $D$ under finite flips makes $D$ comeager. This is the classical topological zero-one law [11, Theorem 21.4, p. 85]; we have given the required binary case directly.

We now use the linearity of the FK-space. For an arbitrary $v\in N_0$, define the finite set

$$
 T_k=\{(x,y,z)\in\{0,1\}^3:x+y-z=v_k\}.
$$

When $v_k=0$ the choices are $(0,0,0)$, $(1,0,1)$, and $(0,1,1)$; when $v_k=1$ they are the bitwise complements of these. Each of the three coordinate projections of $T_k$ onto $\{0,1\}$ is surjective. Thus $\prod_k T_k$ is a nonempty compact Baire space whose three coordinatewise projections to $N_0$ are continuous open surjections. Openness follows by projecting basic cylinders: each finite-coordinate constraint gives an open set in a discrete factor and all other coordinates are free. Under each map the preimage of a comeager set is comeager, since the preimage of a dense open set is dense open.

The three preimages of $D$ therefore intersect. A point of their intersection gives $x,y,z\in D$ with $v=x+y-z$. Consequently $v\in E$ by linearity. All binary sequences lie in $E$, and so does their complex linear span $m_0$. Bennett and Kalton's inclusion theorem [2, Corollary to Theorem 1, p. 514] states that an arbitrary FK-space containing $m_0$ contains $m$; we have just established its hypothesis. Their earlier Theorem 24 [1, p. 577] has a separability hypothesis and announces the removal of separability in [2]. We use the general theorem, not just the separable version. Conversely, if $m\subseteq E$, then $D=N_0$, which is nonmeager and has the Baire property.

Finally the binary slices of Theorem 1 and their complements are nonmeager. They are invariant under finite flips as each hyperplane contains $c_{00}$. The zero-one law already precludes the Baire property, without invoking the inclusion theorem. The comparison preceding Theorem 2 transfers this obstruction and its repaired implication to the historical convention.
$\square$

## Related work and scope
The existence of a dense countable union of proper closed hyperplanes follows from the Josefson–Nissenzweig theorem [6, p. 79], [10], which predates the 1978 questions. Indeed $m/c_0$ is an infinite-dimensional Banach space, as witnessed by the linearly independent block indicators modulo $c_0$. A norm-one weak-star-null sequence of functionals on that quotient lifts isometrically to norm-one functionals on $m$ vanishing on $c_0$. For a fixed $x\in m$ their values tend to zero; choose a unit vector on which a given functional has absolute value greater than $1/2$ and subtract an appropriate multiple of it from $x$ to make the value vanish. The correction has norm less than twice the absolute functional value when that value is nonzero (and is zero otherwise).

The pathology of free ultrafilters in the binary product space is classical; Miller [9, p. 1, arXiv v1] attributes their failure of the Baire property to Sierpiński. More specifically, Bouziad [3, §3, Lemma 3.1 and concluding paragraph, pp. 3, 5, arXiv v1] takes the constant sequence of free-ultrafilter limit functionals $\chi$. Its atomic part is zero. Bouziad's coideal $G_\sigma$ consists of sets $A\subseteq\mathbb N$ on every subset of which the functional vanishes. This is precisely $\{A:\chi(\mathbf1_A)=0\}$: a set outside the ultrafilter has no subset belonging to the ultrafilter. Applying his Lemma 3.1 with the full binary space gives nonmeagerness of that coideal. The proper closed BK-space $\ker\chi\supset c_{00}$ thus refutes DeVos's conjecture by (2), though Bouziad does not state it.

The two-character construction above provides one explicit family for both conjectures with common algebra structure. The zero-one and open-projection arguments give the general Baire-property repair. Neither bare refutation is claimed as a new historical result.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d98822b77fe1be959d90a1e111bc0e64274ea8a2/results/analysis/devos-hartmann-fk-ultrafilter-hyperplanes/lean) verifies both original literal refutations, the density and algebra properties, the real counterexample, nonmeagerness in the historical interval and the failure of the Baire property without additional mathematical premises. For the general repair in Theorem 2 it uses one explicit established premise: the Bennett–Kalton inclusion theorem [2, Corollary to Theorem 1]. The category and linear-span steps are checked, and the historical repair is proved with the Baire property of the image in the real line. The elementary interval-to-line category comparison above gives the relative formulation. All 16 modules were independently replayed successfully; the 35 reported axiom checks list standard Lean axioms only, with the inclusion theorem explicit as a premise of the repair. The general Josefson–Nissenzweig theorem has also been [formalized in ATLAS](https://github.com/Deicyde/atlas-lean/blob/80707e775743ce01792376319d52a219f74289c9/MathlibExt/Analysis/FunctionalAnalysis/JosefsonNissenzweig.lean#L1702); that prior code is not imported, and the present verification uses the direct ultrafilter argument instead.

## AI Usage
OpenAI Dot developed the common argument, formalized it and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed Lean. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2444d1da45a3800e9c41ceb11b70f9103f95e68c/results/analysis/devos-hartmann-fk-ultrafilter-hyperplanes/note.pdf) gave the common hyperplane construction and Baire repair. The revision distinguishes the two authorships, makes the historical category comparison explicit, verifies the real restriction and cites the general 1973 inclusion theorem in place of its separable predecessor. It adds the formal verification and the precise earlier-result attribution. Both original negative answers and the repair are unchanged.

## References

[1] G. Bennett and N. J. Kalton. FK-spaces containing $c_0$. *Duke Mathematical Journal*, 39(3):561–582, 1972. [DOI](https://doi.org/10.1215/S0012-7094-72-03963-4)

[2] G. Bennett and N. J. Kalton. Inclusion theorems for K-spaces. *Canadian Journal of Mathematics*, 25(3):511–524, 1973. [DOI](https://doi.org/10.4153/CJM-1973-052-2)

[3] Ahmed Bouziad. A note on the Schur and Phillips lemmas. *Topology and its Applications*, 320:108229, 2022. [DOI](https://doi.org/10.1016/j.topol.2022.108229) · [arXiv:2208.13468v1](https://arxiv.org/abs/2208.13468v1)

[4] Robert DeVos. Category of sequences of zeros and ones in some FK spaces. *Glasgow Mathematical Journal*, 19(2):121–124, 1978. [DOI](https://doi.org/10.1017/S0017089500003499)

[5] Robert M. DeVos and Frederick W. Hartmann. Sequences of bounded summability domains. *Pacific Journal of Mathematics*, 74(2):333–338, 1978. [DOI](https://doi.org/10.2140/pjm.1978.74.333)

[6] Bengt Josefson. Weak sequential convergence in the dual of a Banach space does not imply norm convergence. *Arkiv för Matematik*, 13:79–89, 1975. [DOI](https://doi.org/10.1007/BF02386198)

[7] Paolo Leonetti. Tauberian theorems for ordinary convergence. *Journal of Mathematical Analysis and Applications*, 519(2):126798, 2023. [DOI](https://doi.org/10.1016/j.jmaa.2022.126798) · [arXiv:2012.03311v1](https://arxiv.org/abs/2012.03311v1)

[8] Paolo Leonetti and Cihan Orhan. On some locally convex FK spaces. *Topology and its Applications*, 322:108327, 2022. [DOI](https://doi.org/10.1016/j.topol.2022.108327) · [arXiv:2205.15048v1](https://arxiv.org/abs/2205.15048v1)

[9] Arnold W. Miller. Ultrafilters with property $(s)$. *Proceedings of the American Mathematical Society*, 137(9):3115–3121, 2009. [DOI](https://doi.org/10.1090/S0002-9939-09-09919-5) · [arXiv:math/0310438v1](https://arxiv.org/abs/math/0310438v1)

[10] A. Nissenzweig. $w^*$ sequential convergence. *Israel Journal of Mathematics*, 22:266–272, 1975. [DOI](https://doi.org/10.1007/BF02761594)

[11] John C. Oxtoby. *Measure and Category*, volume 2 of Graduate Texts in Mathematics. Springer, 1971. [DOI](https://doi.org/10.1007/978-1-4615-9964-7)
