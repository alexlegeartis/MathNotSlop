# Computing maps into a ramified cover of a simple abelian variety

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

Let $X$ be a normal variety with a finite surjective ramified morphism to an abelian variety simple over a finitely generated field $K$ of characteristic zero. We compute all rational maps from a fixed geometrically integral $K$-variety to $X$, including the constant maps. The proof uses Kawamata's product theorem, descent of the connected stabilizer of the branch locus, and effective weak Bombieri–Lang over the function field of the source. No Galois assumption on the cover is needed.

## 1. Scope and output

Javanpeykar [1, p. 1 and Thm 1.6] uses geometrically integral quasi-projective varieties. For a normal variety admitting a finite surjective non-étale map to a geometrically simple abelian variety over a finitely generated field of characteristic zero, he proves finiteness of nonconstant rational maps from any fixed variety after any fixed finite field extension. The following theorem gives an algorithm and also lists the constants. Bartsch [2, §1.1] discusses the obstacle to reducing non-Galois covers to a single uniform tangency condition: unramified sheets may coexist with ramified ones.

**Theorem 1.** Let $K=k(B)$ be a presented finitely generated field of characteristic zero, with $k$ a number field and $B$ smooth projective geometrically integral over $k$. Let $A/K$ be an abelian variety simple over $K$. Let $\pi:X\to A$ be a finite surjective non-étale morphism, with $X$ normal and geometrically integral over $K$. For any geometrically integral $K$-variety $V$, one can list all rational maps $V\dashrightarrow X$ over $K$, including the constants. The list is finite. The same procedure applies over a specified finite extension $L/K$ provided $A_L$ is simple over $L$; in particular this holds for every such $L$ if $A$ is geometrically simple.

The input includes explicit equations, morphisms and field presentations, or equivalent presentations obtained below. The simplicity hypothesis is a promise. The procedure does not use a list of Mordell–Weil generators. It is an algorithm via [3, Theorem 1(2)], not a practical complexity bound. No uniform finite list for a union over $L$ or over $V$ is asserted.

## 2. The geometric point

**Lemma 2.** Under the assumptions on $A,X,\pi$, every positive-dimensional geometrically integral closed $K$-subvariety $W\subseteq X$, including $X$ itself, is of general type.

*Proof.* A finite morphism to $A$ makes $X$ projective. For $W\ne X$ put $S=\pi(W)_{\mathrm{red}}$, a nonempty proper closed $K$-subset since the map is finite. For $W=X$ put
$$
S=\operatorname{Br}(\pi)=\pi(X\setminus\operatorname{Et}(\pi))_{\mathrm{red}}.
$$
This is closed by finiteness, nonempty by non-étaleness, and proper by generic separability. We use only the reduced support.

These supports commute with extension of the ground field. The étale locus does so by flat base change and descent at corresponding points: for the finite-presentation map, flatness descends through the faithfully flat local extensions in a field base change, and vanishing of the relative differentials is likewise tested after such extension. The image of a closed locus under a finite map commutes set-theoretically with base change by nonemptiness of fibers; reductions remain reduced in characteristic zero.

The connected translation stabilizer $H=\operatorname{Stab}_A(S)^0$ is defined over $K$. Indeed the stabilizer is a closed group scheme, the fiber over $[S]$ of the Hilbert-scheme map $a\mapsto[a+S]$; it is smooth in characteristic zero and its identity component commutes with field extension. It is an abelian subvariety, not all of $A$ since $S$ is nonempty and proper. Thus $H=0$ by $K$-simplicity.

Let $T$ be the normalization of $W$ with $q:T\to A$ the induced finite map. In the case $W=X$ take $T=X$, $q=\pi$. Work over $\mathbb C$ via an embedding of $K$. Normality and geometric integrality persist; Kodaira dimension is unchanged, by base change of pluricanonical sections on a smooth projective resolution. Suppose $\kappa(T)<\dim T$. Kawamata [4, Thm 13, printed pp. 257–258] applies to a finite morphism from a complete normal variety to an abelian variety, not necessarily surjective. It gives a finite étale surjection
$$
p:B'\times Y\longrightarrow T_{\mathbb C},\quad
\dim Y=\kappa(T),
$$
where $B'$ is a connected finite étale cover of an abelian variety and $Y$ is complete normal. Here the cover is of $T_{\mathbb C}$ itself, not its resolution, and the product is an isomorphism, not solely a birational model. The last paragraph of Kawamata's proof constructs the cover by a free finite group action, after an étale isogeny base change. A connected finite étale cover of a complex abelian variety is an abelian variety after choosing an origin: analytically it corresponds to a finite-index sublattice, and is projective by finiteness. We have $\dim B'>0$.

No compatibility of the product isomorphism with $q$ needs to be assumed. Write $F=q_{\mathbb C}p$ and choose $y_0\in Y(\mathbb C)$. The morphism
$$
F(b,y)-F(0,y)-F(b,y_0)+F(0,y_0)
$$
vanishes on both coordinate slices through $(0,y_0)$, hence identically by the rigidity lemma [5, Thm 2.1]. It follows that $F(b,y)=h(b)+g(y)$, where $g(y)=F(0,y)$ and $h(b)=F(b,y_0)-F(0,y_0)$ is a homomorphism [5, Cor. 2.2]. Its kernel is finite since $F$ is finite. In particular $h(B')$ is a positive-dimensional connected abelian subgroup.

For $W\ne X$ the image of $F$ is precisely $S_{\mathbb C}$ and is preserved by translations by $h(B')$. For $W=X$, étaleness is local on the source in the étale topology [6], so $\operatorname{Et}(F)=p^{-1}\operatorname{Et}(\pi_{\mathbb C})$. In detail the forward implication follows by shrinking to an open neighbourhood upstairs where the composite is étale, taking its open image under the étale $p$, and descending along the induced surjective étale cover of this image. The reverse implication is composition. Since $p$ is surjective, $\operatorname{Br}(F)=\operatorname{Br}(\pi_{\mathbb C})=S_{\mathbb C}$. Translation by $b_0$ on the first factor intertwines $F$ with translation by $h(b_0)$ on $A_{\mathbb C}$, both isomorphisms. Therefore the same subgroup preserves $S_{\mathbb C}$ in the branch case as well.

In either case $h(B')\subseteq H_{\mathbb C}=0$, a contradiction. We do not assume that Kawamata's product or the individual subgroup is defined over $K$. If desired, the subgroup itself descends to $\bar K$ by density of torsion, all of whose coordinates are algebraic over $K$; the sum of its finitely many conjugates is a positive-dimensional abelian subvariety defined over $K$ inside $H$. Thus $T$, and hence $W$, is of general type. $\square$

## 3. From rational points to maps

*Proof of Theorem 1.* Let $P=K(V)$. It is regular over $K$ by geometric integrality of $V$. Simplicity of $A$ persists over $P$. Indeed any abelian subvariety of $A_{\bar P}$ is the Zariski closure of its torsion points, all in $A(\bar K)$. This closure is defined over $\bar K$: in each degree its homogeneous equations are a space of linear relations among coordinates over $\bar K$, whose rank is unchanged by extending scalars. If the subvariety is defined over $P$, then it is invariant under $\operatorname{Gal}(\bar K/K)$ since every such automorphism lifts to $\operatorname{Gal}(\bar P/P)$ by regularity. It therefore descends to $K$.

A presentation of $P$ is effective. Spread an affine model of $V$ over an open of $B$, take the projective closure of the dominating component, and resolve over $k$. The model remains geometrically integral since $k\subset K\subset P$ is a tower of regular extensions. If first replacing $K$ by a finite extension $L$, a presentation of $L$ can equally be obtained by searching through number fields and smooth geometrically integral projective models with inverse isomorphisms of function fields, checking the finite data exactly. Such a presentation exists by taking the relative algebraic constants and resolving.

Apply the lemma over $P$ to $X_P\to A_P$. Its hypotheses persist, including non-étaleness. Theorem 1(2) of [3] with $Z=\varnothing$ now lists **all** points $X(P)$, because every positive-dimensional geometrically integral closed $P$-subvariety is of general type. These points are exactly the rational maps $V\dashrightarrow X$ over $K$. To remove the constant ones, test all coordinate ratios on a projective chart for membership in $K$: the kernel of $d:P\to\Omega^1_{P/K}$ is the relative algebraic closure of $K$ in $P$ in characteristic zero, which is $K$ by regularity. Differentials are computed by linear algebra. This also handles $\dim V=0$. $\square$

For geometrically simple $A$, the qualitative conclusion including constants also follows from geometric general type of all positive-dimensional subvarieties and strong Bombieri–Lang [7, Theorem C]. The algorithm instead uses [3], which relies on the effective number-field inequality [7, Theorem A]. The distinction matters for simplicity over the ground field: a nontrivial abelian subvariety over an algebraic closure need not descend, whereas the connected stabilizer of a specified ground-field subset does.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. A. Javanpeykar, [Finiteness of non-constant maps over a number field](https://arxiv.org/pdf/2112.11408#page=3), Math. Res. Lett. 30 (2023), no. 5, 1521–1534; p. 1 conventions and Thm 1.6.
2. F. Bartsch, [On the finiteness of maps into simple abelian varieties satisfying certain tangency conditions](https://doi.org/10.1112/blms.70119), §1.1, incl. discussion of the Galois case.
3. A. Kravatskiy, [Effective weak Bombieri–Lang over finitely generated fields](https://opensmallproblems.github.io/notes/effective-weak-lang-fg/), Theorem 1(2).
4. Y. Kawamata, [Characterization of abelian varieties](https://www.numdam.org/article/CM_1981__43_2_253_0.pdf#page=6), Compositio Math. 43 (1981), 253–276, Thm 13 and proof (printed pp. 257–258).
5. J. Milne, [Abelian Varieties](https://www.jmilne.org/math/xnotes/AVs.pdf#page=3), §2, Thm 2.1 and Cor. 2.2.
6. Stacks Project, [Section 35.31](https://stacks.math.columbia.edu/tag/036V), Lemma 35.31.1.
7. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271), Theorems A and C.
