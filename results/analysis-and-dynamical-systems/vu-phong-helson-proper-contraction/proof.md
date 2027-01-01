# Proper contractions with Helson spectrum and no strong decay (1997)

Note 1601. First published 26 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove that both strong-stability clauses of Vũ Quốc Phóng's 1997 Problem 1 have negative answers. On a separable infinite-dimensional reflexive complex Banach space, we construct an invertible contraction with Helson spectrum on the unit circle. The operator and its adjoint strictly decrease the norm of every nonzero vector, yet their nonzero orbits have norms bounded away from zero while tending weakly to zero in both directions. The proof uses a reflexive shift and a strict equivalent norm.

A contraction is completely nonisometric (c.n.i.) if no nonzero invariant subspace carries an isometric restriction. Vũ Quốc Phóng [8, §6, [Problem 1, p. 422](https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38125.pdf#page=22)] considers a contraction $T$ on a Banach space whose adjoint $T^*$ is c.n.i. and whose boundary spectrum $\sigma(T)\cap\mathbb T$ is Lebesgue-null. He asks whether the powers of $T$ are strongly stable, then asks the same question with the stronger requirement that $\sigma(T)\cap\mathbb T$ be a Helson set. We refute both clauses, not the separate invariant-subspace question that follows.

A compact subset $E$ of $\mathbb T=\{z\in\mathbb C:|z|=1\}$ is Helson if every continuous complex function on $E$ is the restriction of a function in $A(\mathbb T)$, the algebra of absolutely convergent Fourier series.

**Theorem 1.** There is a separable infinite-dimensional reflexive complex Banach space $X$ and an invertible contraction $T$ on $X$ whose entire spectrum is a Helson subset of the unit circle. Both $T$ and its Banach adjoint $T^*$ strictly decrease the norm of every nonzero vector. There is $c>0$ such that, for every integer $n$ and all $x\in X$, $f\in X^*$,

$$
 \|T^n x\|\ge c\|x\|,\qquad \|(T^*)^n f\|\ge c\|f\|.
$$

Both orbits nevertheless tend weakly to zero as $|n|\to\infty$.

**Proof.** We start from a weakly null isometric shift with Helson spectrum, then change the norm to force a strict decrease while retaining the uniform lower orbit bound.

*A reflexive shift with restricted spectrum.*
Write $c_0(\mathbb Z)$ for the Banach space of complex sequences converging to zero off finite subsets, with its supremum norm. Theorem 1.1 of Körner [4, p. 6 and the preceding paragraph] supplies a compact weak Kronecker set $E$ carrying a nonzero pseudofunction $h$; weak Kronecker sets are Helson. A pseudofunction is a distribution whose Fourier coefficients tend to zero. Set $g_n=\widehat h(-n)$, a nonzero member of $c_0(\mathbb Z)$.

For $a(z)=\sum_{n\in\mathbb Z}a_nz^n$ in $A(\mathbb T)$, say that a sequence $v\in c_0(\mathbb Z)$ is supported on $E$ if

$$
 \langle a,v\rangle:=\sum_{n\in\mathbb Z} a_n v_n=0
$$

whenever $a$ vanishes in a neighborhood of $E$. This includes $g$: convolve a test function vanishing near $E$ with smooth nonnegative normalized periodic kernels of sufficiently small support tending to the identity. The resulting smooth functions vanish near $E$, so their distributional pairings with $h$ are zero. Their Fourier coefficients converge to $(a_n)$ in $\ell^1$, by dominated convergence (the multiplier of the $n$th coefficient tends to one and has modulus at most one). The pairing with the bounded coefficient sequence passes to the limit. No spectral synthesis of $E$ is assumed.

Let $Z$ be the subspace of all such supported sequences. Each pairing with $a$ is a bounded linear functional of norm at most $\sum_n|a_n|$, so $Z$ is closed in $c_0$. The bilateral shift $S_jv=(v_{k+j})_{k\in\mathbb Z}$ preserves $Z$ in both directions: pairing $a$ with $S_jv$ is the same as pairing $z^j a(z)$ with $v$. It is an isometry and $S_jS_k=S_{j+k}$.

For each $v\in Z$, $S_jv$ converges weakly to zero as $|j|\to\infty$. Indeed, extend any continuous functional on $Z$ to $c_0$ by Hahn–Banach and use the classical identification of the complex dual of $c_0$ with $\ell^1$ [9, PDF p. 52]. To see the identification, evaluate a functional on the coordinate vectors to obtain coefficients $b_k$; testing on finite sums of coordinate vectors with appropriate unit phases shows $\sum |b_k|\le\|f\|$. Finite truncations converge in $c_0$, giving the representation. Then

$$
 \sum_k b_k v_{k+j}\longrightarrow0
$$

by dominated convergence with dominating summable sequence $|b_k|\|v\|_\infty$.

Consequently $K=\{0\}\cup\{S_jg:j\in\mathbb Z\}$ is weakly compact: the map from the one-point compactification of the discrete integers sending the added point to zero is continuous for the weak topology. Its norm-closed absolutely convex hull $W$ is weakly compact by the Krein–Šmulian convex-hull theorem [2, Corollary 2, p. 314]. For the complex-balanced hull, first take scalar multiples of $K$ by the closed unit disk, a weakly compact set by continuity of scalar multiplication; then take its closed convex hull. The norm and weak closures of a convex hull coincide by separation. The set $W$ contains zero, is norm-bounded by $\|g\|_\infty$, and is norm-separable since it is contained in the closed complex linear span of a countable set. It is invariant under every $S_j$.

Apply the Davis–Figiel–Johnson–Pełczyński construction to $W$. Write $B_Z$ for the closed unit ball of $Z$. For $k\ge1$ put $B_k=2^kW+2^{-k}B_Z$ and let $p_k$ be its Minkowski gauge. The space

$$
 Y=\left\{v\in Z:\sum_{k\ge1}p_k(v)^2<\infty\right\},
 \qquad
 \|v\|_Y=\left(\sum_{k\ge1}p_k(v)^2\right)^{1/2}
$$

is Banach, the inclusion $J:Y\to Z$ is bounded and injective, and $W\subset J(B_Y)$. It is reflexive since $W$ is weakly compact and separable since $W$ is norm-separable [2, Lemma 1(i),(ii),(iv), pp. 313–314, and (xi), p. 324]. The complex version follows from the same real gauges because $W$ is complex-balanced, so $p_k(\lambda v)=|\lambda|p_k(v)$. The real and complex weak topologies agree, using real parts of complex functionals. In particular $g\in J(Y)$ and $Y\ne\{0\}$.

Since each $S_j$ preserves $W$ and $B_Z$, it preserves every $B_k$ and hence every gauge $p_k$. It therefore induces a surjective linear isometry $U_j$ on $Y$ satisfying $JU_j=S_jJ$ and $U_jU_k=U_{j+k}$. This operator lift is already part of [2, Lemma 1(viii), p. 316] (see also [5, Theorem 2.9, pp. 393–394]). Write $U=U_1$. For any $y\in Y$, the weak closure of the bounded two-sided $U_j$ orbit is weakly compact by reflexivity. The coordinates $J(U_jy)_k=(Jy)_{k+j}$ tend to zero; hence every weak cluster point along the cofinite filter must have all $J$-coordinates zero. Injectivity of $J$ makes the cluster point zero. Compactness then proves convergence to zero in the weak topology along the entire cofinite filter.

To localize the spectrum, fix $\lambda\notin E$. Take a smooth function $b(z)$ on $\mathbb T$ agreeing with $(\lambda-z)^{-1}$ on a neighborhood of $E$: when $\lambda\in\mathbb T$, multiply this reciprocal by a smooth cutoff equal to one on a smaller neighborhood and vanishing near $\lambda$. Its Fourier coefficients $b_n$ are absolutely summable by integrating by parts twice, and its Fourier series equals $b$ [1, §11A, Theorem 11.27, pp. 351–352]. Thus

$$
 R_b=\sum_{n\in\mathbb Z} b_n U_n
$$

converges in operator norm on $Y$. By taking coordinates under $J$,

$$
 J(R_b y)_k=\sum_n b_n(Jy)_{k+n}=\langle b,S_kJy\rangle .
$$

The Wiener function $(\lambda-z)b(z)-1$ vanishes near $E$. Applied to $S_kJy\in Z$, its pairing gives

$$
 \lambda\langle b,S_kJy\rangle-\langle b,S_{k+1}Jy\rangle
 =(Jy)_k.
$$

Hence $J((\lambda I-U)R_b y)=Jy$ for every $y$, so $(\lambda I-U)R_b=I$. Each $U_n$ commutes with $U$, and their absolutely norm-convergent sum does also; thus $R_b(\lambda I-U)=I$. This proves $\sigma(U)\subset E$. We need not identify the spectrum with the support of the initial pseudofunction.

*The strict equivalent norm.*
For $n\in\mathbb Z$ let $a_n=1+(1+e^{-n})^{-1}$, so $1<a_n<2$ and $a_n<a_{n+1}$. On $Y$ put

$$
 N(y)=\|y\|_Y+\sup_n a_n |(Jy)_n|.
$$

The second term is the supremum norm of the weighted sequence $D(Jy)$, where $D(v)_n=a_n v_n$. Since the weights are bounded, $D$ is a bounded operator on $c_0$. This is the inherited norm on the graph of $DJ$ in the $\ell^1$ direct sum $Y\oplus_1c_0$, hence a genuine complex norm. With $L=1+2\|J\|$,

$$
 \|y\|_Y\le N(y)\le L\|y\|_Y.
$$

Completeness, reflexivity and separability are preserved by equivalence of norms.

For $y\ne0$, the sequence $Jy$ is not zero. The sequence $a_n|(Jy)_{n+1}|$ tends to zero at both ends and is nonzero, so its positive maximum occurs at an integer $k$. The next weight is strictly larger, and

$$
 \sup_n a_n|(JUy)_n|
 =a_k|(Jy)_{k+1}|<a_{k+1}|(Jy)_{k+1}|
 \le\sup_n a_n|(Jy)_n|.
$$

Since $U$ is an isometry for the old norm, $N(Uy)<N(y)$ for every nonzero $y$. The same norm equivalence gives $N(U_j y)\le L N(y)$ for every integer $j$. Applying it to the inverse $U_{-j}$ yields $N(U_j y)\ge L^{-1}N(y)$.

*Passage to the dual.*
Give $Y$ the norm $N$, write $X=Y^*$ and let $T=U^*$ be the complex-linear Banach adjoint. The space $X$ is reflexive and separable. For the separability assertion, choose a norm-dense sequence $(y_j)$ in $Y$ and, by Hahn–Banach, functionals $f_j$ of norm at most one with $f_j(y_j)=N(y_j)$. If their closed linear span in $Y^*$ were proper, a nonzero functional on its normed quotient (composed with the quotient map) would annihilate every $f_j$. By reflexivity that functional is evaluation at a nonzero $y\in Y$. Choose $j$ with $N(y-y_j)<N(y)/3$. Then $f_j(y)=0$, so $N(y_j)=|f_j(y_j-y)|\le N(y_j-y)<N(y)/3$, while the reverse triangle inequality gives $N(y_j)>2N(y)/3$, a contradiction. Thus the closed span is all of $Y^*$, and $X$ is separable.

The operator $T$ is invertible, with inverse $U_{-1}^*$. All its integer powers are bounded by $L$, so $\|T^n x\|\ge L^{-1}\|x\|$. Reflexivity identifies $T^*=U^{**}$ isometrically with $U$ through the canonical embedding. Thus $T^*$ has the same strictness and lower norm bound. In particular no nonzero vector has its norm preserved by $T^*$, which excludes every nonzero invariant subspace with an isometric restriction.

To see strictness for $T$ itself, let $x\in X$ be nonzero. Since $U$ is invertible, $Tx\ne0$. Each nonzero continuous functional on a reflexive space attains its norm at a unit vector (take a norming bidual element by Hahn–Banach and use surjectivity of the canonical inclusion). Choose $y$ with $N(y)=1$ and $\|Tx\|=|x(Uy)|$. We obtain

$$
 \|Tx\|\le\|x\|N(Uy)<\|x\|.
$$

In particular $T$ is a contraction. The weak convergence of $U_ny$ is unchanged by the equivalent norm; for $x\in X$ any functional on $X$ is evaluation at a vector of $Y$, and therefore $T^n x$ tends weakly to zero in both directions. The same holds for $T^*$ under the bidual identification. The space $X$ is nonzero by Hahn–Banach, and cannot be finite-dimensional: in finite dimension weak convergence of an orbit implies norm convergence, contrary to its positive uniform lower bound.

Finally, spectrum is invariant under continuous linear equivalence, and the spectrum of the adjoint is contained in that of the operator: the adjoint of an inverse of $\lambda I-U$ is an inverse of $\lambda I-U^*$. Therefore $\sigma(T)\subset E$. The spectrum is compact, and Tietze extension gives the Helson property for this compact subset of $E$. Every Helson set has Haar (hence angular Lebesgue) measure zero [3, p. 418]. Thus both of Phóng's spectral hypotheses hold. Neither $T$ nor $T^*$ is strongly stable, indeed neither nonzero orbit decays in norm.
$\square$

## Related work and scope
Mustafayev [6, Theorem 3.2, p. 979] proves strong decay of a power-bounded Hilbert-space orbit under weak convergence and appropriate local Helson spectrum. The Hilbert-space result in [7, Theorem 2.2, p. 61] instead uses a two-index correlation limit. These results do not contradict the example in a reflexive Banach space.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/14ddf8e707378170ceb770ca050caafae1e69aa7/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/lean) verifies the actual supported sequence model, invariant gauge lift, resolvent, equivalent graph norm, strictness on the space and dual, weak convergence, uniform two-sided lower bounds, separability, infinite dimension and the Helson and angular-null properties of the spectrum. Six established mathematical results are explicit theorem premises: Körner's pseudofunction theorem in the reflected-coefficient formulation; the complex $c_0$ dual representation; the Krein–Šmulian hull theorem; the reflexive and separable DFJP gauge construction; the existence of the Wiener local reciprocal; and the Helson-null theorem. Their hypotheses and applications are justified above. The invariant lift, coordinate resolvent and separable-dual argument are proved within the formalization; the six stated premises are not discharged there. All 27 modules were independently replayed and the nine Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the construction, refined the argument and formalized the revised proof. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, mathematical argument and formal correspondence, and replayed the Lean modules. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2aeb530cd95aaadf614e25acf22b079ebe0450f1/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/note.pdf) used a cyclic span and an auxiliary equality between the spectrum and the initial pseudofunction support. The revised proof uses the full separable DFJP space and derives the sufficient spectral inclusion directly; it also spells out the supported coefficient model and graph norm and adds formal verification. The stated counterexample is unchanged.

### Scope of the earlier Markdown supplement

The [earlier Markdown proof](https://github.com/alexlegeartis/MathNotSlop/blob/2aeb530cd95aaadf614e25acf22b079ebe0450f1/results/analysis-and-dynamical-systems/vu-phong-helson-proper-contraction/proof.md) also asserted a companion characterization of general compact sets $E_0$ supporting a nonzero pseudofunction via containing the spectrum of an invertible, doubly power-bounded, proper contraction and adjoint on a nonzero separable reflexive space, with two-sided weakly null orbits. This assertion was not in the original paper PDF or TeX. It is not restated as a theorem in this revision and is not Lean-verified here.

## References

[1] Sheldon Axler. *Measure, Integration & Real Analysis*, volume 282 of Graduate Texts in Mathematics. Springer, 2020. [doi:10.1007/978-3-030-33143-6](https://doi.org/10.1007/978-3-030-33143-6)

[2] W. J. Davis, T. Figiel, W. B. Johnson, and A. Pełczyński. Factoring weakly compact operators. *Journal of Functional Analysis*, 17(3):311–327, 1974. [doi:10.1016/0022-1236(74)90044-5](https://doi.org/10.1016/0022-1236(74)90044-5)

[3] Raouf Doss. Elementary proof of a theorem of Helson. *Proceedings of the American Mathematical Society*, 27(2):418–420, 1971. [doi:10.1090/S0002-9939-1971-0271644-7](https://doi.org/10.1090/S0002-9939-1971-0271644-7)

[4] Thomas W. Körner. [A Pseudofunction on a Helson Set. I](https://www.numdam.org/item/AST_1973__5__3_0/). In *Pseudofunctions and Helson Sets*, volume 5 of Astérisque, pages 3–224. Société Mathématique de France, 1973.

[5] Michael Megrelishvili. Reflexively representable but not Hilbert representable compact flows and semitopological semigroups. *Colloquium Mathematicum*, 110(2):383–407, 2008. [doi:10.4064/cm110-2-5](https://doi.org/10.4064/cm110-2-5)

[6] H. S. Mustafayev. The behavior of the orbits of power bounded operators. *Operators and Matrices*, 8(4):975–997, 2014. [doi:10.7153/oam-08-54](https://doi.org/10.7153/oam-08-54)

[7] Heybetkulu S. Mustafayev. Power bounded operators on Hilbert space and Helson set. *Proceedings of the Institute of Mathematics and Mechanics*, 51(1):59–65, 2025. [doi:10.30546/2409-4994.2025.51.1.1013](https://doi.org/10.30546/2409-4994.2025.51.1.1013)

[8] Vũ Quốc Phóng. Almost periodic and strongly stable semigroups of operators. *Banach Center Publications*, 38:401–426, 1997. [doi:10.4064/-38-1-401-426](https://doi.org/10.4064/-38-1-401-426)

[9] I. F. Wilde. [Functional analysis](https://www.math.chalmers.se/Math/Grundutb/GU/MMA120/A14/lecture%20notes/%5BWilde_I.%5D_Functional_analysis_%28lecture_notes%29%28BookZZ.org%29.pdf). Lecture notes, King's College London.
