# Failure of first countability for the ideal-space topology (1995)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 26 December 2026; revised 31 December 2026.

We show that Ferdinand Beckhoff’s ideal-space topology $\tau_\infty$ (1995) need not be first countable even for a separable uniform algebra. In a square-zero extension of an infinite-dimensional separable Hilbert space, the directions of the one-dimensional ideals excluded from an open neighborhood of zero are exactly the norm-compact, phase-invariant subsets of the unit sphere. Baire’s theorem then excludes a countable local base. A quotient onto this algebra gives the uniform-algebra example. The same construction treats the compact-avoidance topology $\tau_c$, whose failure of first countability also follows from earlier work.

## The ideal-space topologies

Let $\operatorname{Id}(A)$ be the set of all closed two-sided ideals of a complex Banach algebra $A$, including $0$ and $A$. For each positive integer $k$ let $S_k(A)$ consist of its submultiplicative seminorms $p$ satisfying $p(a)\le k\|a\|$ for all $a\in A$, with the topology of pointwise convergence. Each ideal $I$ is the kernel of its quotient seminorm $q_I(a)=\|a+I\|_{A/I}$, which belongs to $S_1(A)$. Thus the kernel map $\kappa_k:S_k(A)\to\operatorname{Id}(A)$ is surjective. Let $\tau_k$ be its quotient topology and define

$$
\tau_\infty=\bigcap_{k\ge1}\tau_k.
$$

These are the decreasing topologies introduced by Beckhoff [(1995, Section 3)](https://doi.org/10.4064/sm-115-2-189-205). In particular $\tau_\infty$ is the intersection of open-set topologies, not their join. A sequence of seminorms converging pointwise in a single $S_k(A)$ induces a convergent sequence of kernels in $\tau_\infty$.

The topology $\tau_c$ has basic open sets

$$
U(C)=\{I\in\operatorname{Id}(A):I\cap C=\varnothing\},
 \qquad C\subset A\text{ norm-compact}.
$$

In [(1995, Lemma 17)](https://doi.org/10.4064/sm-115-2-189-205), Beckhoff proves $\tau_c\subset\tau_\infty$. To recall the argument, $\kappa_k^{-1}(U(C))$ for nonempty $C$ consists of the seminorms with $\min_{a\in C}p(a)>0$. Since the seminorms in $S_k(A)$ are uniformly $k$-Lipschitz, pointwise convergence is uniform on each compact $C$, by a finite-net argument. Thus every such inverse image is open. The empty $C$ gives the entire space.

Beckhoff [(1995, p. 201, before Proposition 21)](https://doi.org/10.4064/sm-115-2-189-205) asks whether $\tau_\infty$ must be first or second countable on the ideal space of a separable Banach algebra. After Theorem 25 he again asks:

> whether $\tau_\infty$ and/or $\tau_c$ satisfy the first (or even better the second) countability axiom if the Banach algebra is separable
>
> Beckhoff, [p. 205, after Theorem 25](https://matwbn.icm.edu.pl/ksiazki/sm/sm115/sm11527.pdf#page=9) (1995).

We construct a negative example for $\tau_\infty$. The same example works for $\tau_c$, a clause that is also a consequence of Beckhoff’s later results (see Related Work).

## A square-zero extension

Let $H$ be an infinite-dimensional separable complex Hilbert space, with inner product linear in its second variable. On $A=\mathbb C\oplus_1H$ put

$$
(\lambda,x)(\mu,y)=(\lambda\mu,\lambda y+\mu x),\qquad
 \|(\lambda,x)\|=|\lambda|+\|x\|.
$$

This is a separable unital commutative Banach algebra: completeness follows from that of the factors, and the triangle inequality gives submultiplicativity. Its ideal $\{0\}\oplus H$ has zero multiplication. For a unit vector $v$ let $I_v=\{0\}\oplus\mathbb Cv$, a nonzero closed two-sided ideal, and set $S=S(H)=\{v\in H:\|v\|=1\}$. Multiplying $v$ by a complex scalar of modulus one does not change $I_v$; we call a subset of $S$ invariant under these operations phase-invariant.

**Theorem 1.** In $\operatorname{Id}(A)$, for either $\tau_\infty$ or $\tau_c$, the sets

$$
E(U)=\{v\in S:I_v\notin U\},
$$

where $U$ is an open neighborhood of the zero ideal, are exactly the norm-compact phase-invariant subsets of $S$. Neither topology has a countable neighborhood base at zero, even on the subspace $\{0\}\cup\{I_v:v\in S\}$. In particular neither is first or second countable.

The key to the result is that norm-separated directions still give ideals that approach zero along a subsequence in the quotient topology. This is possible because the seminorms used to specify convergence need not be the quotient norms.

*Proof.* First suppose that $U$ is $\tau_\infty$-open and contains zero. If $E(U)$ is not relatively norm-compact, choose an $\varepsilon$-separated sequence $(v_n)$ in it for some $\varepsilon>0$. By weak sequential compactness of the closed Hilbert unit ball, pass to a subsequence $v_n\rightharpoonup v$ with $\|v\|\le1$. Here we use the reflexive-space theorem of Brezis [(2011, Theorem 3.18, p. 69)](https://doi.org/10.1007/978-0-387-70914-7): a bounded sequence in a reflexive Banach space has a weakly convergent subsequence. A Hilbert space is reflexive (for example by uniform convexity, [(2011, Theorem 3.31)](https://doi.org/10.1007/978-0-387-70914-7)); applying the real version to its underlying real Hilbert space also gives convergence of both parts of each complex inner product.

If $\|v\|=1$, the Hilbert space identity for $\|v_n-v\|^2$ implies norm convergence, a contradiction. Thus $\|v\|<1$. Set $w_n=v_n-v$ and

$$
d_n=\langle w_n,v_n\rangle\longrightarrow 1-\|v\|^2>0.
$$

Discarding finitely many indices, we can assume $|d_n|$ is bounded below by a positive constant. The complex-linear functionals

$$
\phi_n(y)=\frac{\langle w_n,y\rangle}{d_n}
$$

have uniformly bounded norms, satisfy $\phi_n(v_n)=1$, and tend to zero on every fixed $y\in H$. Consequently the oblique projections

$$
T_ny=y-\phi_n(y)v_n
$$

have kernel $\mathbb Cv_n$, are uniformly bounded, and converge strongly to the identity on $H$.

Define $p_n(\lambda,y)=|\lambda|+\|T_ny\|$. These are submultiplicative seminorms, since

$$
\begin{aligned}
 p_n((\lambda,x)(\mu,y))
 &\le |\lambda\mu|+|\lambda|\|T_ny\|+|\mu|\|T_nx\|\\
 &\le p_n(\lambda,x)p_n(\mu,y).
\end{aligned}
$$

There is a fixed positive integer $k$ with $p_n(a)\le k\|a\|$ for every $a\in A$. All belong to $S_k(A)$ and converge pointwise to the original norm. Since $\ker p_n=I_{v_n}$ and the limiting kernel is zero, we have $I_{v_n}\to0$ in $\tau_\infty$. This contradicts $I_{v_n}\notin U$. Thus $E(U)$ is relatively compact.

The map $v\mapsto I_v$ from the norm sphere to $\operatorname{Id}(A)$ is continuous for $\tau_\infty$. Indeed the seminorm

$$
q_{I_v}(\lambda,y)=|\lambda|+\|y-\langle v,y\rangle v\|
$$

is the quotient seminorm and varies pointwise continuously with $v$ in $S$. It belongs to $S_1(A)$. Composing with $\kappa_1$ proves the assertion. Hence $E(U)$ is closed in the norm sphere, and compactness follows. Phase invariance follows from the definition. This also applies to every $\tau_c$-open $U$, since $\tau_c\subset\tau_\infty$.

For the converse, if $E\subset S$ is compact and phase-invariant, then $C=\{(0,v):v\in E\}$ is compact in $A$ and avoids zero. The open neighborhood $U(C)$ of zero excludes precisely the directions in $E$: a line meets $C$ if and only if a unit representative of that line lies in $E$. This includes the empty set.

If $(U_n)_{n\ge1}$ is a countable open neighborhood base at zero, then for every $v\in S$ some $U_n$ is contained in $U(\{(0,v)\})$. Such a $U_n$ excludes $I_v$. The compact sets $E(U_n)$ must therefore cover $S$. But this would cover $H$ by the countably many compact sets

$$
\{0\},\qquad
 \{t v:0\le t\le j,\ v\in E(U_n)\}\quad(j,n\ge1).
$$

Every compact subset of an infinite-dimensional Hilbert space has empty interior (a closed ball of positive radius contains a separated orthonormal sequence after translation and rescaling). Baire’s theorem gives the desired contradiction. The same proof applies to the relative topology on zero and the line ideals: relative open neighborhoods lift to ambient open neighborhoods of zero. This proves all countability assertions. $\square$

## Passing to a quotient

Beckhoff [(1995, Proposition 5, p. 193)](https://doi.org/10.4064/sm-115-2-189-205) proved that the pullback of ideals under a continuous algebra homomorphism is $\tau_\infty$-continuous, and is a homeomorphism onto its image if the homomorphism is onto. In particular failure of first countability for $\tau_\infty$ passes from a quotient to the original algebra. We recall the seminorm argument here because it also gives a statement about the local compact exclusions for both topologies.

**Theorem 2.** Let $B$ be a Banach algebra admitting a bounded surjective complex algebra homomorphism $\pi:B\to\mathbb C\oplus_1 H$ as above. Put $J=\ker\pi$ and $I'_v=\pi^{-1}(I_v)$. For every open neighborhood $U$ of $J$ in either $\tau_\infty$ or $\tau_c$, the excluded directions $\{v\in S:I'_v\notin U\}$ form a compact phase-invariant set. Neither topology is first countable at $J$, including on the subspace consisting of $J$ and these pulled-back line ideals. If $\pi$ has a bounded complex-linear right inverse, then every compact phase-invariant set is realized as such an excluded set.

*Proof.* An excluded separated sequence as in Theorem 1 has seminorms $p_n\circ\pi$, which are uniformly bounded and converge pointwise to $\|\pi(\cdot)\|$ in a single $S_k(B)$. Their kernels are $I'_{v_n}$ and the limiting kernel is $J$. This proves relative compactness of the excluded set. The map $v\mapsto I'_v$ is continuous because the seminorms $q_{I_v}\circ\pi$ vary pointwise continuously in one bounded family (increase $k$ to exceed $\|\pi\|$). Closedness follows, as does phase invariance. Both topologies are covered by the inclusion of $\tau_c$ in $\tau_\infty$.

For each $v\in S$ choose an element $b_v\in B$ satisfying $\pi(b_v)=(0,v)$. The neighborhood $U(\{b_v\})$ of $J$ excludes $I'_v$. Hence a countable local base would give a compact cover of $S$, which was just ruled out. The same relative-neighborhood argument gives the subspace assertion.

If $R:A\to B$ is a bounded complex-linear right inverse and $E\subset S$ is compact phase-invariant, the compact set $\{R(0,v):v\in E\}$ avoids $J$, and its avoidance neighborhood excludes exactly $E$. No such right inverse is needed just to prove the failure of first countability. $\square$

## A separable uniform algebra

**Theorem 3.** There exists a separable unital uniform algebra on a compact metrizable space for which neither $\tau_\infty$ nor $\tau_c$ on its ideal space is first countable.

*Proof.* Use the same Hilbert space $H$, and let $K$ be the closed unit ball of its continuous complex-linear dual $H^*$, with the weak-star topology. Equivalently, $K$ is the closed subset of

$$
\prod_{h\in H}\{z\in\mathbb C:|z|\le\|h\|\}
$$

defined by the linearity equations. It is compact by product compactness. A countable dense set of vectors of $H$ gives countably many evaluations separating its points, so the resulting continuous injection of $K$ into a countable product of compact metric disks is a homeomorphism onto its image. Thus $K$ is metrizable.

For $h\in H$ write $e_h(\xi)=\xi(h)$, $\xi\in K$. These continuous functions satisfy $\|e_h\|_\infty=\|h\|$ by the Hilbert space norm-attaining functional. Let $B\subset C(K)$ be the uniform closure of the complex polynomials in finitely many of the functions $e_{h_j}$, where $(h_j)$ is a fixed countable orthonormal basis. They separate points of $K$, and their closure contains the constants. The polynomials with rational real and imaginary coefficients form a countable dense subset of $B$. Therefore $B$ is a separable uniform algebra, semisimple because evaluation characters detect nonzero functions. Moreover $e_h\in B$ for all $h\in H$ by approximation in norm by the span of the basis.

We use the constant and linear terms of the polynomials to produce the required quotient. For such a polynomial function $f$ and $\xi\in K$, the polynomial $z\mapsto f(z\xi)$ on $|z|\le1$ has constant coefficient $f_0=f(0)$ and linear coefficient $\xi(h_f)$, for a uniquely determined $h_f\in H$. This follows by expanding the polynomial into homogeneous parts; the linear part is a finite linear combination of the evaluation functions. Even if $f$ is written in different ways as a polynomial, the coefficients of $z\mapsto f(z\xi)$ coincide for every $\xi$, and the evaluations distinguish the vector $h_f$.

Both coefficients have norm at most $\|f\|_\infty$: this is Cauchy’s coefficient inequality at radius one for an entire polynomial [(2024, p. 4, Cauchy’s Inequality)](https://people.math.harvard.edu/~siu/math113/9_some_theorems_as_consequences_of_cauchy_integral_formula_and_power_series_expansion.pdf). In detail, the coefficient of order $n$ is the $n$th derivative at zero divided by $n!$, and Cauchy’s estimate applies because $z\xi\in K$ for $|z|\le1$. In particular $|f_0|\le\|f\|_\infty$ and $\|h_f\|=\sup_{\xi\in K}|\xi(h_f)|\le\|f\|_\infty$. The map

$$
\pi(f)=(f_0,h_f)\in\mathbb C\oplus_1 H
$$

is linear and bounded by $2\|f\|_\infty$. Multiplying polynomials shows that the constant and linear terms of $fg$ are respectively $f_0g_0$ and $f_0h_g+g_0h_f$; hence $\pi$ is an algebra homomorphism. It extends by continuity to $B$ and remains multiplicative. It is onto, since the affine functions $\lambda+e_h$ lie in $B$ and are sent to $(\lambda,h)$. This affine map is also a bounded complex-linear right inverse, of norm at most one. Applying Theorem 2 finishes the proof; it gives the same compact-exclusion description at $\ker\pi$ for the pulled-back line ideals. $\square$

## Related Work

Beckhoff [(1996, Theorem 6, p. 69)](https://matwbn.icm.edu.pl/ksiazki/sm/sm118/sm11817.pdf#page=4) proves that, for a compact family containing all finite unions of convergent sequences with their limits in a separable Banach algebra, normality and first and second countability of its topology are equivalent. His subsequent paper recalls this result [(1997, p. 2860)](https://doi.org/10.1090/S0002-9939-97-03831-8). The family of all norm-compact subsets is not normal in [(1997, Example 1, p. 2865)](https://doi.org/10.1090/S0002-9939-97-03831-8), for the algebra of continuous functions on $[0,1]$ differentiable at zero with norm

$$
\|f\|_\infty+\sup_{0<t\le1}\left|\frac{f(t)-f(0)}{t}\right|.
$$

This algebra is separable because $f(t)=f(0)+tg(t)$ with $g$ continuous on $[0,1]$, giving an equivalent norm on $\mathbb C\oplus C[0,1]$. Thus the negative answer for $\tau_c$ was already a consequence of those results. Beckhoff [(1996, p. 65)](https://matwbn.icm.edu.pl/ksiazki/sm/sm118/sm11817.pdf#page=2) also uses line ideals of $\mathbb C^2$ with zero multiplication and avoidance of its compact unit sphere to distinguish compact-family topologies. Our infinite-dimensional example uses oblique projections to obtain the compact-exclusion characterization for $\tau_\infty$. Beckhoff’s further work on countability [(1997)](https://doi.org/10.1007/BF02844284) addresses the weak ideal-space topology; we could not inspect its full text.

Beckhoff [(1995, Theorem 23)](https://doi.org/10.4064/sm-115-2-189-205) had already characterized metrizability of $\tau_\infty$ in terms of Hausdorffness in the separable setting. Somerset [(1999)](https://doi.org/10.1112/S0024611599001677) established a first-countability dichotomy for the different topology $\tau_r$, and Feinstein and Somerset [(1998, Theorem 1.2)](https://doi.org/10.1112/S0024609398004512) obtained non-first-countable examples for $\tau_r$ on uniform algebras without spectral synthesis. Feinstein, Kaniuth and Somerset [(2002, Sections 1–2)](https://doi.org/10.1006/JFAN.2002.3964) study the Hausdorff property of both $\tau_r$ and $\tau_\infty$ for Banach $*$-algebras. Non-Hausdorffness does not itself rule out first countability for $\tau_\infty$. The compact-complement description in Theorem 1 and the explicit square-zero and uniform-algebra counterexamples provide a direct argument for $\tau_\infty$. They use Beckhoff’s original topology and quotient mechanism, not a new general quotient principle. We could not inspect the full 1998 synthesis paper [(1998)](https://doi.org/10.1093/qmathj/49.4.501) or Khodaiemehr’s 2011 thesis [(2011)](https://doi.org/10.13140/RG.2.2.27082.98244), whose abstract concerns spectral synthesis and Hausdorffness. We make no exhaustive priority claim.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/e235edbd8e019384317ee6ef76cb14781c4b9120/results/analysis/beckhoff-ideal-topology-first-countability/lean) checks the actual ideal topologies, the concrete square-zero Banach algebra on complex $\ell^2(\mathbb N)$, the compact-exclusion characterizations and the failures of both countability axioms, the pullback along a bounded surjection, and the genuine separable uniform algebra and its affine section. The 21 modules have been independently replayed. Two ordinary established theorems are explicit inputs to the checked proof: weak sequential compactness of the Hilbert unit ball [(2011, Theorem 3.18)](https://doi.org/10.1007/978-0-387-70914-7) and the Cauchy coefficient inequality for complex polynomials on the unit disk [(2024, p. 4)](https://people.math.harvard.edu/~siu/math113/9_some_theorems_as_consequences_of_cauchy_integral_formula_and_power_series_expansion.pdf). The first is used in Theorems 1–2, and the second additionally in Theorem 3. Neither input is an assumption on ideal spaces.

Related already-formalized ingredients in Mathlib are the [sequential Banach–Alaoglu theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Module/WeakDual.lean#L370) for a separable normed space, the [Fréchet–Riesz representation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Dual.lean#L135) of a Hilbert space dual, and [Cauchy’s estimate for iterated derivatives](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Liouville.lean#L44). The particular applications to the two inputs remain outside the checked development; we do not claim that those bridges have been formally replayed. The exact declarations and input sources are listed in the accompanying formalization.

## AI Usage

OpenAI Dot developed the counterexamples, the compact-exclusion argument and the formalization.

## AI Reviewers

Separate AI reviewers checked the source question, the mathematical proof and both established inputs. An independent Lean replay checked all 21 modules.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/beckhoff-ideal-topology-first-countability/note.pdf) gave the same examples and local description. This revision clarifies the prior quotient and compact-family results, uses the weak-star ball model and the Cauchy coefficient estimate in the uniform-algebra construction, and records the formal verification with its two explicit inputs. The mathematical conclusions are unchanged.
## References

1. Ferdinand Beckhoff. Topologies on the space of ideals of a Banach algebra. *Studia Mathematica*, 115(2):189–205, 1995. [DOI](https://doi.org/10.4064/sm-115-2-189-205).
2. Ferdinand Beckhoff. Topologies of compact families on the ideal space of a Banach algebra. *Studia Mathematica*, 118(1):63–75, 1996. [DOI](https://doi.org/10.4064/sm-118-1-63-75).
3. Ferdinand Beckhoff. Countability properties of the ideal space of a Banach algebra and $d$-algebras. *Rendiconti del Circolo Matematico di Palermo*, 46:451–464, 1997. [DOI](https://doi.org/10.1007/BF02844284).
4. Ferdinand Beckhoff. Topologies on the ideal space of a Banach algebra and spectral synthesis. *Proceedings of the American Mathematical Society*, 125(10):2859–2866, 1997. [DOI](https://doi.org/10.1090/S0002-9939-97-03831-8).
5. Haim Brezis. *Functional Analysis, Sobolev Spaces and Partial Differential Equations*. Springer, New York, 2011. [DOI](https://doi.org/10.1007/978-0-387-70914-7).
6. J. F. Feinstein, E. Kaniuth, and D. W. B. Somerset. Spectral synthesis and topologies on ideal spaces for Banach $*$-algebras. *Journal of Functional Analysis*, 196:19–39, 2002. [DOI](https://doi.org/10.1006/JFAN.2002.3964), [arXiv:math/9909173v1](https://arxiv.org/abs/math/9909173v1).
7. J. F. Feinstein and D. W. B. Somerset. A note on ideal spaces of Banach algebras. *Bulletin of the London Mathematical Society*, 30(6):611–617, 1998. [DOI](https://doi.org/10.1112/S0024609398004512), [arXiv:math/9809085v1](https://arxiv.org/abs/math/9809085v1).
8. Hossein Khodaiemehr. Spectral synthesis and topologies on the ideal space of a Banach algebra. Master's thesis, Tarbiat Modares University, 2011. [DOI](https://doi.org/10.13140/RG.2.2.27082.98244).
9. Yum-Tong Siu. [Some Useful Theorems in Complex Analysis as Consequences of Cauchy's Integral Formula and Power Series Expansion](https://people.math.harvard.edu/~siu/math113/9_some_theorems_as_consequences_of_cauchy_integral_formula_and_power_series_expansion.pdf). Math 113 lecture notes, Harvard University, lecture 9, 2024.
10. D. W. B. Somerset. Spectral synthesis for Banach algebras. *Quarterly Journal of Mathematics*, 49(4):501–521, 1998. [DOI](https://doi.org/10.1093/qmathj/49.4.501).
11. D. W. B. Somerset. Ideal spaces of Banach algebras. *Proceedings of the London Mathematical Society*, 78(2):369–400, 1999. [DOI](https://doi.org/10.1112/S0024611599001677).
