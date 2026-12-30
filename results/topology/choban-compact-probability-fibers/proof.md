# Compact fibers of induced probability maps (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

Under the usual Radon convention, an open continuous surjection with compact point fibers from a paracompact p-space induces a surjection on Radon probability measures with compact point fibers. The key is that every Radon probability on the range assigns arbitrarily large mass to a compact set whose whole inverse image is compact. This answers Choban's Question 15.12 affirmatively in its standard interpretation. If one instead imposes the additional Baire-inner-regularity axiom literally printed in his 2006 article, the answer is negative even for a constant map from a compact Hausdorff space.

## Original question and measure conventions

Choban [1, Question 15.12, p. 2348] asks whether an open compact continuous surjection $f:X\to Y$ from a paracompact $p$-space induces a compact mapping $P(f):P(X)\to P(Y)$. All spaces in the article are completely regular and Hausdorff (p. 2320). A compact map here means one whose point fibers are compact; it need not be closed. By the characterization of paracompact $p$-spaces recalled in [1, p. 2322], such an $X$ is a perfect preimage of a metrizable space.

There is an important distinction between two readings of $P(X)$. Write $P(X)$ for the ordinary compact-inner-regular Borel probability measures, with their weak topology defined by bounded continuous real functions. In [1, p. 2323], however, the printed axiom M3 requires for every Borel set $H$
$$
\mu(H)=\sup\{\mu(L):L\subseteq H,\ L\in\operatorname{Ba}(X)\},
$$
where $\operatorname{Ba}(X)$ is the Baire sigma algebra. On a general compact Hausdorff space this extra axiom is not equivalent to inner regularity by compact sets. The next page (p. 2324) asserts that all Dirac measures belong to $P(X)$ and identifies tightness with compact inner regularity on Borel sets. Theorem 6.1, claims 3, 5 and 6 (p. 2330), also uses the usual compact Hausdorff theory. As the ordinal example in Section 3 shows, these statements are incompatible with literal M3. The same author's 2017 article [3, p. 2] explicitly uses closed inner approximation for Borel measures and compact inner approximation for Radon measures. This corroborates the ordinary Radon interpretation. We treat both readings of the same original question.

## 1. The ordinary Radon theorem

**Theorem.** Let $f:X\to Y$ be an open continuous surjection of completely regular Hausdorff spaces, all of whose point fibers are compact. Suppose $g:X\to M$ is a perfect map to a metrizable space. For every $\mu\in P(Y)$ and $\varepsilon>0$ there is a compact set $K\subseteq Y$ such that
$$
\mu(K)>1-\varepsilon,\qquad f^{-1}(K)\text{ is compact}.
$$
Consequently $P(f)$ is a continuous surjection with compact point fibers.

In particular, the ordinary Radon answer to Question 15.12 is affirmative. We do not assert that $f$ or $P(f)$ is globally proper or closed.

## 2. Proof

Fix $\mu\in P(Y)$; the empty-range case is vacuous. Take $0<\varepsilon<1$, which suffices for arbitrary positive $\varepsilon$. Let $S=\operatorname{supp}\mu$ consist of the points whose every neighborhood has positive measure. Then $S$ is closed and $\mu(S)=1$. Indeed, $Y\setminus S$ is a union of open null sets, each compact subset of that union being contained in a finite union of them. Radon inner regularity gives $\mu(Y\setminus S)=0$. Every nonempty relatively open set of $S$ consequently has positive measure.

Let $\mathcal K(M)$ be the space of nonempty compact subsets of $M$ with the Vietoris topology, and define
$$
F:S\longrightarrow\mathcal K(M),\qquad F(y)=g(f^{-1}\{y\}).
$$
All its values are nonempty compact sets. For each open $O\subseteq M$, the hit set is
$$
\{y\in S:F(y)\cap O\ne\varnothing\}=S\cap f(g^{-1}(O)),
$$
which is relatively open. Thus $F$ is lower semicontinuous.

### 2.1. Separable reduction

Choose a compatible metric $d$ on $M$, not necessarily complete. For every integer $n\ge1$ choose a locally finite open cover $\mathcal V_n$ by sets of diameter less than $1/n$, by refining the cover by balls of radius $1/(3n)$. For every $V\in\mathcal V_n$ meeting $F(S)=\bigcup_{y\in S}F(y)$, put
$$
U_V=\{y\in S:F(y)\cap V\ne\varnothing\}.
$$
These are nonempty relatively open sets and thus have positive measure. At each $y$, only finitely many indexed sets $U_V$ contain it, because a compact set meets only finitely many elements of a locally finite family.

Choban [1, p. 2323] attributes countability of point-finite nonempty open families on the measure support to [2]. For the indexed family used here, the argument is as follows. In a finite measure space, an uncountable indexed point-finite family of measurable positive-measure sets would contain distinct indices $V_1,V_2,\ldots$ whose measures are all at least $1/j$ for some integer $j\ge1$. The decreasing tail unions $\bigcup_{i\ge m}U_{V_i}$ then each have measure at least $1/j$. Their intersection also has measure at least $1/j$ by continuity from above, contradicting point-finiteness.

Hence only countably many $V\in\mathcal V_n$ meet $F(S)$. Choose one point in $V\cap F(S)$ for each such $V$. Their union over $n$ is countable and dense in $F(S)$, since the chosen points at level $n$ form a $1/n$-net. Therefore $M_0=\overline{F(S)}^{\,M}$ is a separable metric space. Every $F(y)$ lies in $\mathcal K(M_0)$ and lower semicontinuity persists for relative open subsets of $M_0$. This reduction needs no separability assumption on $X$, $Y$, or $M$.

### 2.2. Borel measurability and almost continuity

The map $F:S\to\mathcal K(M_0)$ is Borel measurable for the full Vietoris topology. In fact, the inverse images of lower subbasic open sets are open by lower semicontinuity. For an open set $O\subseteq M_0$ with nonempty closed complement $C$, the inverse images of upper subbasic open sets satisfy
$$
\{y:F(y)\subseteq O\}
=\bigcup_{m\ge1}\{y:F(y)\cap\{z:d(z,C)<1/m\}=\varnothing\}.
$$
The equality holds because a compact set disjoint from a closed set has positive distance from it. Each set on the right is relatively closed. If $C$ is empty then the inverse image is $S$ itself. The full hyperspace $\mathcal K(M_0)$ is second countable: finite lists from a countable base of $M_0$ give a basis of Vietoris neighborhoods, by compactness of the individual values. It follows that inverse images of all open sets are Borel.

We now use the classical Radon-measure Lusin principle for maps into metric spaces (Fremlin [4, Theorem 2B]); the following direct argument is sufficient in this setting. Take a countable base $(B_j)_{j\ge1}$ for $\mathcal K(M_0)$ and put $E_j=F^{-1}(B_j)$. These are Borel in the closed subspace $S$, hence Borel in $Y$. Choose a compact $L\subseteq S$ with $\mu(L)>1-\varepsilon/2$, and compact sets $C_j\subseteq E_j$, $D_j\subseteq S\setminus E_j$ with
$$
\mu(S\setminus(C_j\cup D_j))<\varepsilon/2^{j+2}.
$$
Such choices are possible by compact inner regularity. Put
$$
K=L\cap\bigcap_{j\ge1}(C_j\cup D_j).
$$
This is compact, being closed in $L$, and
$$
\mu(K)>1-\varepsilon/2-\sum_{j\ge1}\varepsilon/2^{j+2}>1-\varepsilon.
$$
The inverse image $E_j\cap K=C_j\cap K$ is clopen in $K$, since its complement in $K$ equals $D_j\cap K$. The countable basis criterion now shows that $F|_K$ is continuous into the full Vietoris space. This argument uses neither a Polish target nor a standard Borel structure on the domain.

### 2.3. Compact inverse image

Continuity of $F|_K$ makes its image a compact subset of $\mathcal K(M_0)$. Its union
$$
T=\bigcup_{y\in K}F(y)
$$
is compact in $M_0$, hence in $M$. Indeed, given an open cover of $T$, each $F(y)$ lies in a finite union of its members. The corresponding upper Vietoris neighborhoods cover the compact family $F[K]$, and a finite subcover supplies a finite cover of $T$. This is the standard compact-union property (see also Gutev and Valov [8, Proposition 2.3]).

Since $g$ is perfect, $g^{-1}(T)$ is compact. The set $f^{-1}(K)$ is a closed subset of $X$ contained in this compact set, because $K$ is compact and $Y$ is Hausdorff. It is therefore compact, proving the first assertion.

### 2.4. Compactness of the measure fiber

Consider $\mathcal L_\mu=\{\nu\in P(X):f_*\nu=\mu\}$. The pushforward map is continuous, since testing against $h\in C_b(Y)$ amounts to testing against $h\circ f\in C_b(X)$. Thus $\mathcal L_\mu$ is closed in $P(X)$, since the weak topology on $P(Y)$ is Hausdorff. By the preceding result, for every $\varepsilon>0$ there exists a compact set $H=f^{-1}(K)$ such that
$$
\nu(H)=\mu(K)>1-\varepsilon\qquad(\nu\in\mathcal L_\mu).
$$
This is uniform tightness of the entire measure fiber.

We recall directly why it implies compactness here, without any Prohorov-space hypothesis. As in Choban [1, Theorem 6.1, claims 5–6, p. 2330] and Banakh [7], identify $P(X)$ with the subspace of $P(\beta X)$ of measures having full inner mass on compact subsets of $X$. The latter ambient space is compact in its weak topology by the Riesz representation theorem and weak-* compactness of the positive norm-one functionals on $C(\beta X)$. For compact $H\subseteq X$, the function $\nu\mapsto\nu(H)$ is upper semicontinuous on $P(\beta X)$. Every point of the closure of $\mathcal L_\mu$ in $P(\beta X)$ therefore assigns mass at least $1-\varepsilon$ to the corresponding $H$ above. Letting $\varepsilon$ tend to zero shows that all these closure points belong to $P(X)$. Since $\mathcal L_\mu$ is closed there, it equals its compact closure in $P(\beta X)$. Thus every point fiber is compact. This is the sufficient direction of the earlier uniform-tightness criterion of Topsøe [6, p. 190], not a new Prohorov theorem.

### 2.5. Surjectivity

Surjectivity of the induced map already follows from the source [1, Corollary 11.4, pp. 2333–2334]. It can also be seen directly. Choose compact $K_n\subseteq Y$ with $\mu(K_n)>1-2^{-n}$ and compact preimages, and replace $K_n$ by the union of the first $n$ of these sets. They are then increasing with $\mu(\bigcup_nK_n)=1$. Write $K_0=\varnothing$, and let $\mu_n$ be the restriction of $\mu$ to $K_n\setminus K_{n-1}$, considered as a finite Radon measure on $K_n$. Each compact Hausdorff surjection $f^{-1}(K_n)\to K_n$ induces a surjection on probability measures: its compact image contains all finitely supported probabilities, which are dense in $P(K_n)$ [1, Theorem 6.1, claim 3]. By scaling, $\mu_n$ lifts to a finite nonnegative Radon measure $\nu_n$ on $f^{-1}(K_n)$, including the zero-mass case.

The countable sum $\nu=\sum_n\nu_n$ is a Radon probability on $X$. Indeed, the total masses are summable with sum one; inner approximation of any Borel set follows by truncating the sum and then approximating by a finite union of compact subsets. Since $f_*\nu=\sum_n\mu_n=\mu$, the pushforward is onto. This completes the proof.

## 3. Literal axiom M3: a negative answer

Write $P_B(X)$ for probabilities obeying the literal M1–M3 conditions and tightness requirement as printed in the 2006 paper, with the same weak topology against bounded continuous functions. The following example also works if this literal class is intersected with the ordinary Radon class.

Let $X=[0,\omega_1]$ be the ordinal interval with its order topology, $Y$ a singleton, and $f:X\to Y$ the constant map. This is an open continuous surjection with a compact fiber, and $X$ is compact Hausdorff and hence a paracompact $p$-space (the constant map is perfect).

For each countable ordinal $\alpha<\omega_1$, the singleton $\{\alpha\}$ belongs to the Baire sigma algebra. At zero and at successor ordinals it is clopen; for a nonzero countable limit $\alpha$ choose an increasing sequence $\beta_n$ cofinal in $\alpha$, giving
$$
\{\alpha\}=\bigcap_{n\ge1}(\beta_n,\alpha],
$$
an intersection of clopen ordinal intervals. Thus $\delta_\alpha$ satisfies M3: whenever a Borel set contains $\alpha$, the Baire subset $\{\alpha\}$ witnesses inner mass one, and otherwise its mass is zero. It is also tight, so $\delta_\alpha\in P_B(X)$.

Every continuous real function $h$ on $[0,\omega_1]$ equals $h(\omega_1)$ on a tail. For each integer $n\ge1$, continuity at $\omega_1$ gives a countable ordinal $\gamma_n$ with $|h(t)-h(\omega_1)|<1/n$ for $t>\gamma_n$. The supremum $\gamma=\sup_n\gamma_n$ is still countable, so $h(t)=h(\omega_1)$ for $t>\gamma$. Sets whose indicators are constant on some tail $(\gamma,\omega_1]$ form a sigma algebra by this same countable-supremum property, and it contains every zero set of a continuous real function. Hence it contains all Baire sets. In particular any Baire subset not containing $\omega_1$ is bounded below $\omega_1$, and the only Baire subset of $\{\omega_1\}$ is empty. Literal M3 therefore excludes $\delta_{\omega_1}$.

More strongly, no probability $\nu$ satisfying M3 has the continuous-test functional $h\mapsto h(\omega_1)$, regardless of whether such a $\nu$ is ordinarily Radon. Each initial segment $[0,\alpha]$ for $\alpha<\omega_1$ is clopen with indicator zero at $\omega_1$, so $\nu([0,\alpha])=0$. Every Baire subset of $[0,\omega_1)$ is bounded, and therefore has $\nu$-mass zero. Applying M3 to the two Borel sets gives
$$
\nu([0,\omega_1))=0,\qquad \nu(\{\omega_1\})=0,
$$
contradicting $\nu(X)=1$.

The net $(\delta_\alpha)_{\alpha<\omega_1}$ has continuous-function evaluations converging to $h(\omega_1)$ for every $h\in C(X)$. Were $P_B(X)$ compact, its continuous evaluation image in the Hausdorff product $\mathbb R^{C(X)}$ would be compact and hence closed, forcing that missing evaluation functional into the image. This contradiction proves that $P_B(X)$ is noncompact. Since $P_B(Y)$ is a singleton, the induced constant pushforward has the whole noncompact $P_B(X)$ as its fiber. Thus Question 15.12 has a negative answer if literal M3 is imposed.

This does not contradict the ordinary Radon theorem. Ordinary $P(X)$ contains $\delta_{\omega_1}$ and is compact for this $X$, in agreement with the customary statements in the 2006 source and the 2017 definition.

## Related work and scope

The standard ingredients above are the perfect metrizable representation of a paracompact $p$-space, the point-finite support countability result attributed in [1, p. 2323] to Choban [2], the classical Lusin principle [4], the compact-union property [8], and the sufficient uniform-tightness criterion [6]. The full text of [2] has not been consulted; the cited point-finite assertion is explicitly attributed to it in the 2006 source, where the exact question is still posed. Topsøe [5, Theorem 3.13 and Corollary 3.14, pp. 15–16] studies upper-semicontinuous compact-valued correspondences and closed-map inverses, and [6, pp. 198–199] treats related perfect-map situations. Banakh [7, Theorem 2.2] proves preservation of perfect maps, while Proposition 2.10 concerns openness over separable metric spaces and Theorem 2.14 concerns inverse supports. Gutev and Valov [8, Theorem 3.1] obtain large-mass compact selections on sieve-complete domains. These are distinct from the present lower-semicontinuous inverse correspondence of a merely open compact map on the original class of domains.

The contribution is the simultaneous compact preimage of a measure-dependent large compact subset, obtained by combining the separable reduction and the Lusin argument, and its application to Choban's exact compact-fiber question. The ordinal example clarifies the alternative literal interpretation; it is not a separate historical question or independent novelty claim.

## References

1. M. M. Choban, [Mappings and Prohorov spaces](https://doi.org/10.1016/j.topol.2005.07.003), *Topology and its Applications* **153** (2006), 2320–2350; [Question 15.12, p. 2348](https://ibn.idsi.md/sites/default/files/imag_file/1-s2.0-S0166864105001781-main.pdf#page=29).
2. M. M. Choban, [Spaces, mappings and compact subsets](https://cmsm4.math.md/publications/basm/issues/y2001-n2/9878/), *Buletinul Academiei de Științe a Republicii Moldova. Matematica* (2001), no. 2, 3–52.
3. M. M. Cioban, [Selections of set-valued mappings via applications](https://system.lm-ns.org/index.php/lm-ns/article/download/1384/1342), *Libertas Mathematica (new series)* **37** (2017), no. 2, 1–12.
4. D. H. Fremlin, [Measurable functions and almost continuous functions](https://www1.essex.ac.uk/maths/people/fremlin/Fr81.pdf), *Manuscripta Mathematica* **33** (1981), 387–405.
5. F. Topsøe, [Measure spaces connected by correspondences](https://doi.org/10.7146/math.scand.a-11061), *Mathematica Scandinavica* **30** (1972), 5–45.
6. F. Topsøe, [Compactness and tightness in a space of measures with the topology of weak convergence](https://doi.org/10.7146/math.scand.a-11520), *Mathematica Scandinavica* **34** (1974), 187–210.
7. T. Banakh, [Topology of probability measure spaces, I: The functors P_tau and P-hat](https://doi.org/10.30970/ms.5.1.65-87), *Matematychni Studii* **5** (1995), 65–87; [arXiv:1112.6161v2](https://arxiv.org/abs/1112.6161v2).
8. V. Gutev and V. Valov, [Sections, selections and Prohorov's theorem](https://doi.org/10.1016/j.jmaa.2009.06.063), *Journal of Mathematical Analysis and Applications* **360** (2009), 377–379; [arXiv:1003.4024](https://arxiv.org/abs/1003.4024).

## AI Usage

OpenAI Dot developed the ordinary Radon proof and the distinction between the two printed measure conventions.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original formulation, the mathematical proof, and related literature, and re-reviewed the revised statement and literal-axiom counterexample.
