# Simultaneous power tests for rational functions on abelian varieties

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let rational functions on an abelian variety over a number field be evaluated on a translate of a finitely generated subgroup. We compute a finite partition by Boolean combinations of lattice cosets on which the lattice of all prime-valuation vectors is constant and all products can be tested for being powers in the field. One partition works for arbitrary signed product exponents and all power exponents. It also decides integrality outside a prescribed set of primes. The central observation is to order the prime divisors by heights on their own quotients, rather than by a single height on the ambient variety. This works even if the divisors are singular or have positive-dimensional stabilizers. We use the effective truncated Vojta inequality of OpenAI.

## 1. The statement

Let $A/K$ be an abelian variety over a number field. Let
$$
 X(\mathbf n)=Q+\gamma(\mathbf n),\qquad
 \gamma(\mathbf n)=\sum_{j=1}^k n_j P_j,\qquad
 \mathbf n\in\mathbb Z^k,\quad Q,P_j\in A(K).
$$
No independence or density is assumed. Fix $f_1,\ldots,f_t\in K(A)^\times$ and a nonempty open $U\subseteq A$ on which they are regular and nowhere zero. Only indices with $X(\mathbf n)\in U$ are valid. For $\mathbf a=(f_i(X))_i$ define
$$
 V(\mathbf a)=\sum_{\mathfrak q}\mathbb Z(v_{\mathfrak q}(a_i))_{i=1}^t\subseteq\mathbb Z^t,\qquad
 \mathbf a^\lambda=\prod_i a_i^{\lambda_i},
$$
where $\mathfrak q$ runs over the finite primes of $K$ with integral normalized valuations. Fix a finite set $S_0$ of such primes.

**Theorem 1.** The valid indices admit a computable finite partition into Boolean combinations of cosets of subgroups of $\mathbb Z^k$ with the following properties.

1. On each part, $V(\mathbf a)$ is constant and computable, without saturation.
2. On each part one can compute a finitely generated abelian group $M$ and a homomorphism $\Psi:\mathbb Z^t\to M$ such that for all $\lambda\in\mathbb Z^t$ and all $m\ge2$,
$$
 \mathbf a^\lambda=1\iff\Psi(\lambda)=0,\qquad
 \mathbf a^\lambda\in(K^\times)^m\iff\Psi(\lambda)\in mM .
$$
3. On each part, for every $\lambda$, either the product is never integral outside $S_0$, or it equals a single computable $S_0$-integer throughout. The alternatives are decidable.

Thus the fixed power-cover case of [2] admits a partition independent of both exponent inputs. Unlike the product-of-elliptic-curves argument [3], the functions need not come from individual factors, nor even from curves. Adjoining fixed elements of $K^\times$ to the list also allows tests modulo a given finitely generated multiplicative group. The assertion does not extend to arbitrary semiabelian varieties: on $\mathbb G_m$ with $X(n)=2^n$, the relation lattice for $(X,2)$ varies with $n$.

## 2. Exact height estimates on abelian varieties

All varieties in this step are over a number field $F$ containing the data in use. We may take a common finite Galois extension of $K$ for the finite list of constructions at any one stage. Write $w(\mathfrak p)=\log\mathrm N\mathfrak p/[F:\mathbb Q]$ and $w(T)=\sum_{\mathfrak p\in T}w(\mathfrak p)$. After spreading the geometric data, let $S$ contain all bad primes. For $P$ off an effective Cartier divisor $D$, denote its contact order at $\mathfrak p\notin S$ by $c_{\mathfrak p}(P,D)$.

### Heights with fixed signs

For an effective divisor $E$ on a smooth projective variety choose a line bundle $N$ so positive that $N$ and $N(E)$ are globally generated. Choose generators $(u_i)$ for $N$ and generators $(v_j)$ for $N(E)$ including every $\sigma_E u_i$, where $\sigma_E$ is the canonical section. Fix $h_E=h_v-h_u$, the difference of the two projective heights. Off $E$ each local contribution is the logarithm of
$$
 \max_j |v_j(P)|_v\ /\ \max_i |(\sigma_E u_i)(P)|_v
$$
with the sections compared in a common frame. The sum is $h_E$ by the product formula and every term is nonnegative. At the good finite places the two generating systems still generate, so
$$
 h_E(P)\ \ge\ \sum_{\mathfrak p\notin S} c_{\mathfrak p}(P,E) w(\mathfrak p).
 \tag{1}
$$
Tensor products of presentations use all pairwise products of sections separately in numerator and denominator. Thus we may take sums, differences and pullbacks of these heights exactly, as allowed in [1, Theorem A]. This avoids any unknown comparison constants.

### Two consequences of Theorem A

Let $Y/F$ be a positive-dimensional abelian variety.

**Lemma 2.** For a reduced ample divisor $D$ on $Y$ with the above height, outside a computable proper closed subset containing $D$ we have
$$
 w\{\mathfrak p\notin S:c_{\mathfrak p}(P,D)=1\}\ge \tfrac12 h_D(P)+2,\qquad P\in Y(F).
 \tag{2}
$$
If $T\subset Y$ is closed of codimension at least two, $L$ is ample with a specified height, and $\eta>0$ is rational, outside another computable proper closed subset containing $T$ we have
$$
 w\{\mathfrak p\notin S:P\bmod\mathfrak p\in T\}\le\eta h_L(P),\qquad P\in Y(F).
 \tag{3}
$$
For the empty $T$ we need (3) only for nonnegative $h_L$. As in [1], the archimedean places are always omitted from contact sums. We take $S$ large enough for all models below; any larger prescribed finite exclusion is allowed before the calls to [1].

*Proof.* Resolve $D$ or principalize the ideal of $T$ by a sequence $\pi:Z\to Y$ of blowups in smooth centers [4, Theorems 1.0.1–2]. Blowups of Cartier centers are isomorphisms and can be omitted. In either case $Z$ is smooth projective and
$$
 K_Z=\sum_e \kappa_e E_e,\qquad \kappa_e\ge1
$$
for every exceptional prime divisor. Indeed a translation-invariant volume form on $Y$ has no zeros. A blowup along a smooth center of codimension $c\ge2$ contributes $c-1$ to the new exceptional divisor by the Jacobian in a blowup chart; the previous effective divisor pulls back effectively. Group conjugate components if needed. Use the exact height $h_{K_Z}=\sum_e\kappa_e h_{E_e}$, nonnegative off the exceptional locus.

For (3) write $\mathcal I_T\mathcal O_Z=\mathcal O_Z(-B)$. Since $T$ has codimension at least two, $B$ has only exceptional components. Choose $b\ge1$ with $B\le bK_Z$ coefficientwise. Use the additive presentation for $h_B$. The lifted point $\widetilde P$ outside the exceptional locus satisfies
$$
 w\{\mathfrak p\notin S:P\bmod\mathfrak p\in T\}
 \le h_B(\widetilde P)\le b h_{K_Z}(\widetilde P).
$$
The first inequality follows from (1) for the exceptional components, since the ideal equality holds on the chosen models and the proper lift reduces to a point of $B$ at each such prime. In [1] on $Z$ take empty boundary, big bundle $\pi^*L$, parameter $\eta/b$, relative degree one, and an integer $C$ with $d(F)+C\le0$, where $d(F)=\log|\operatorname{Disc}F|/[F:\mathbb Q]$. This proves (3).

For (2) let $D'$ be the reduced strict transform, smooth (possibly disconnected) or with simple normal crossings. Then $\pi^*D=D'+B$ with $B$ effective exceptional, and again $B\le bK_Z$ for some $b\ge1$. Use [1] first with empty boundary, big bundle $\pi^*\mathcal O(D)$, parameter $1/(8b)$ and $d(F)+C\le0$. Then use boundary $D'$ with the same big bundle, parameter $1/8$ and $d(F)+C\le-1$, changing the exceptional set. These choices are permitted since $\dim Z>0$. At a lift outside the excluded loci the presentations give
$$
 \begin{aligned}
 \tfrac78 h_D(P)&\le h_D(P)-b h_{K_Z}(\widetilde P)\\
 &\le h_{K_Z+D'}(\widetilde P)
 =h_D(P)+h_{K_Z}(\widetilde P)-h_B(\widetilde P)\\
 &\le N^{(1)}_S(D',\widetilde P)+\tfrac18 h_D(P)-1 .
 \end{aligned}
$$
Every contact with $D'$ gives a contact with $D$ downstairs. The radical weight for $D$ is therefore at least $3h_D(P)/4+1$. Twice the radical weight minus the total weight counted with multiplicities is at most the weight of contacts of order one. Apply (1) to obtain (2).

The constant $+2$ in (2) comes from prescribing the additive constant in the second call, not from a uniform numerical bound for small points.

In both arguments first discard the complement of an open subset of $Y$ over which $\pi$ is an isomorphism, as well as the images under $\pi$ of all exceptional loci returned by [1] and of the exceptional divisors. Properness makes these images closed. Each excluded subset upstairs has dimension strictly less than $\dim Z=\dim Y$, so its image is proper. At every remaining $F$-point there is a unique $F$-lift, outside all excluded loci, and proper models provide its reductions even when the point reduces to a center. The finite set $S$ is fixed before the calls; it includes the primes needed for these models and the identities of divisors and ideals, not any primes depending on $P$. $\square$

## 3. Quotient heights and integral generation

For a nonempty reduced divisor $D$ on an abelian variety take $H=\operatorname{Stab}(D)^0$ and the quotient $q:A\to Y=A/H$ [5, Theorem 2.7.2]. The image $D^*$ with reduced structure is a divisor, $D=q^*D^*$ since the quotient is smooth and the support is saturated, and $D^*$ has finite stabilizer. It is ample. Indeed, over the algebraic closure the translates
$$
 (D^*+a)+(D^*+b)+(D^*-a-b)
$$
belong to $|3D^*|$ by the theorem of the square [6, Remark 6.9]. They have no common point. If $x,y$ are in one fiber of the resulting complete linear system then every translate containing $x$ must contain $y$: otherwise choose $b$ so that the last two translates avoid $y$. Thus $x-D^*\subseteq y-D^*$, necessarily equality since the two reduced supports have the same number of prime components. Each fiber is finite by the finite stabilizer. A proper quasi-finite map is finite, proving ampleness.

On the current abelian variety take the distinct geometric prime divisors $D_1,\ldots,D_\ell$ in the union of the supports of the $f_i$. Write
$$
 d_j=(\operatorname{ord}_{D_j} f_i)_{i=1}^t,\qquad W=\sum_{j=1}^{\ell}\mathbb Z d_j .
$$
If $\ell=0$ all functions are constant. Otherwise take the above quotients $q_j:A_F\to Y_j$ for the divisors separately, and put $h_j=h_{D_j^*}\circ q_j$. For each pair let $Y_{ij}$ be the image of $(q_i,q_j)$ in $Y_i\times Y_j$ and $T_{ij}$ the intersection on $Y_{ij}$ of the two pulled-back divisors. This intersection has codimension at least two or is empty: a common prime divisor would pull back along the smooth surjection $A_F\to Y_{ij}$ to a common component of $D_i,D_j$. The sum of the two line bundles pulled back to $Y_{ij}$ is ample, by restriction from the product; its height there pulls back to $h_i+h_j$ exactly.

Take $F/K$ as above and omit a finite set of primes of $K$ containing $S_0$, all primes ramified in $F/K$ and all those required for good models, maps, sections, divisor identities and intersections, including those used in Section 4. Denote the excluded places upstairs also by $S$. Compute all single and pair estimates in Lemma 2 for this common $S$. Pull each excluded subset back to $A_F$ by the corresponding surjection to $Y_j$ or $Y_{ij}$. Each pullback is proper. Discard their union, its Galois conjugates and $A\setminus U$. This gives a computable proper closed subset over $K$. Off it all the lifts required by Lemma 2 exist on their respective factors; no simultaneous lift to a new resolution of $A$ is needed.

For a remaining $X\in A(K)$ and one good $\mathfrak p$ over $\mathfrak q$ we have the integral row identity
$$
 v_{\mathfrak q}(\mathbf a)=\sum_j c_{\mathfrak p}(X,D_j)d_j .
 \tag{4}
$$
Indeed the equality of principal divisors with their geometric decomposition holds over the good models and $e(\mathfrak p/\mathfrak q)=1$. We do not sum over $\mathfrak p\mid\mathfrak q$. In particular the good rows lie in $W$.

Order the $D_j$ by decreasing $h_j(X)$ with ties arbitrary. For the current $D_i$ use (2) for $q_i(X)$; its contact orders agree with those for $D_i$. Discard the simultaneous contacts with every later $D_j$ using (3) on $Y_{ij}$ with $\eta=1/(8\ell)$. The weight discarded is bounded by
$$
 \sum_{j\ \mathrm{later}}\frac{h_i(X)+h_j(X)}{8\ell}
 \le\frac14 h_i(X).
$$
There remains weight at least $h_i(X)/4+2$ of simple contacts avoiding all later supports. At any such prime (4) equals $d_i$ plus an integral linear combination of earlier rows. Induction, using subtraction in the lattice of good valuation rows, gives
$$
 \sum_{\mathfrak q\ \mathrm{good}}\mathbb Z v_{\mathfrak q}(\mathbf a)=W. \tag{5}
$$
The ordering depends on $X$ but the conclusion and the excluded set do not. This uses pairwise contact estimates of the kind studied by Silverman [7] and Goel [8]. It does not require a bound on the relative heights of all points on the orbit.

## 4. All integral products

An earlier row in (4) might mask a pole of a later one. We therefore need an additional argument for integrality; equality of the row lattices alone does not test inequalities.

There are finitely many sign patterns of $(d_j\lambda)_{j=1}^\ell$. For each nonzero realizable pattern, choose one integral witness $\lambda'$ by linear arithmetic and put $g=\prod_i f_i^{\lambda_i'}$. Such $g$ is nonconstant. Both poles and zeros occur, since a regular function on a complete integral variety is constant. Write $D^-,D^+$ for the reduced polar and zero supports.

Quotient by the connected stabilizer of $D^-$, obtaining $q:A_F\to Y$. The image $B^-$ is reduced ample by Section 3. On the complement of $B^-$, the function $g$ is regular on the entire inverse image, since $A_F$ is normal and there are no poles there. It descends to a rational function on $Y$: the proper smooth quotient has geometrically connected fibers and $q_*\mathcal O_{A_F}=\mathcal O_Y$. Thus $D^+$ also comes from a reduced divisor $B^+$ on $Y$. The intersection $B^-\cap B^+$ has codimension at least two or is empty.

Include these finitely many constructions in the common choice of $F,S$. Use (2) for $B^-$ and (3) for $B^-\cap B^+$ with $\eta=1/4$ and line bundle $\mathcal O(B^-)$. As before, pull back and discard the finitely many proper exceptional sets and their conjugates. Outside them weight at least $h_{B^-}(q(X))/4+2$ remains of primes meeting $B^-$ but not $B^+$. At any such prime some negative support is met upstairs and no positive one is met. By (4) the valuation of $\mathbf a^\lambda$ is strictly negative for every exponent vector of the chosen pattern, whether or not it equals the witness. This is a good prime, hence outside $S_0$.

Consequently integrality outside $S_0$ forces $W\lambda=0$. Conversely if $W\lambda=0$ the function product has zero divisor and is a constant in $K^\times$, so the test is simply the integrality of that constant. The exclusions depend on the finite sign list only.

## 5. Exact exceptional parameters

Let $Z$ be the accumulated proper closed subset. The preceding arguments apply on its complement. For indices giving a point in $Z$ apply [2, Theorem 3] to the closed immersion $Z-Q\hookrightarrow A$, which is finite. Every $K$-point landing in it has a unique $K$-lift. Thus the output is exactly the preimage of $Z$, not merely a set containing it.

More precisely the output consists of finitely many $b+D\Lambda$ and connected $K$-subgroups $H$ with $\gamma(\Lambda)\subseteq H$ and
$$
 Q+\gamma(b)+[D]H\subseteq Z .
$$
The last inclusion follows from the morphism in [2, Theorem 3]. Since multiplication by $D\ge1$ is surjective geometrically, $Q+\gamma(b)+H\subseteq Z$, so $\dim H<\dim A$. The argument does not require $Z$ normal, or any lift of an arbitrary quotient point chosen in advance. Every coset comes with the actual basepoint $Q+\gamma(b)$.

On each coset parametrize $\Lambda$ by an integer basis, restrict the functions to this translate of $H$ and translate back to $H$. Restrict the open set too. If its inverse image is empty discard the coset; otherwise the restricted functions are nonzero rational functions on $H$, well-defined on the new open set. Apply the whole argument again. Dimension decreases and the zero-dimensional case is constant. The new maps of parameters are injective affine lattice maps, preserving Boolean combinations of cosets. Process overlaps by keeping the first applicable piece. The resulting finite partition carries (5) and the integrality criterion for the current restricted functions.

For effectivity, geometric components, stabilizers and images are obtained by polynomial elimination over algebraic number fields. Quotient data can also be found by enumerating projective group varieties and surjective homomorphisms with the stated kernel, testing smoothness, group identities, image and kernel; existence follows from [5]. Resolutions and principalizations can be found by [4], or by searching the sequences of smooth centers and checking the resulting ideal identities and smooth crossing conditions. All line bundles, generating sections and isomorphisms entering the presentations are given by finite algebraic data. Spread the entire finite list of constructions at a given stage outside finitely many primes by clearing denominators and removing the primes of failed generation, smoothness and ideal identities, checked on finite affine covers. Only then request the exceptional sets in [1]. Their inverse images and projections in characteristic zero require no new primes for the estimates. This algorithm does not compute an entire Mordell–Weil group.

## 6. From valuations to elements

On any resulting piece choose an integral unimodular matrix $C$ with $WC$ generated by $s_j e_j$ for $1\le j\le r$, where $s_j>0$ are the Smith factors. Write $g_j=\prod_i f_i^{C_{ij}}$ for the transformed functions on the current abelian variety. For $j>r$ these are constant; otherwise
$$
 \operatorname{div}g_j=s_j\Delta_j
$$
for an integral $K$-divisor $\Delta_j$, since the divisibility holds for every geometric row. Such a divisor is Cartier by smoothness. It need not be principal.

If $\operatorname{div}g=s\Delta$, put $\mathcal L=\mathcal O(\Delta)$, so $\mathcal L^{\otimes s}$ is trivial. Let $X,X'$ be valid and $X=X'+[2s]T$ for a $K$-point $T$. Write $\pi=t_{X'}\circ[2s]$ and $\mathcal N=t_{X'}^*\mathcal L$. The multiplication formula [6, Corollary 6.6] gives, for $n=2s$,
$$
 \pi^*\mathcal L\simeq\mathcal N^{\otimes n(n+1)/2}
 \otimes([-1]^*\mathcal N)^{\otimes n(n-1)/2}\simeq\mathcal O ,
$$
since both exponents are divisible by $s$. The isomorphism is over $K$; even geometric triviality suffices by base change on global sections. Hence $\pi^*\Delta=\operatorname{div}h$ for $h$ over $K$ and $\pi^*g=c h^s$ for $c\in K^\times$. Evaluation at $T,0$ gives $g(X)/g(X')\in(K^\times)^s$. These evaluations are legitimate: the support is avoided and rational functions with zero local divisor on a normal variety are units there.

Refine the current parameter lattice modulo $L=\operatorname{lcm}_{j\le r}(2s_j)$, taking $L=1$ for $r=0$. Choose one actual representative $X'$ per nonempty piece by integer linear arithmetic, and write $\mathbf a'=(f_i(X'))_i$. The modulus is determined by the divisor rows at this stage, not by a bound on the heights or valuations of the specialized values. No global periodicity on the entire original parameter space is asserted. Points on that piece differ by $L$-multiples over $K$. In transformed coordinates the ratios to the representative are $s_j$-th powers for $j\le r$ and one otherwise. Thus every prime-valuation vector agrees with the representative's modulo $W$. Together with (5) this gives $V(\mathbf a)=W+V(\mathbf a')$ on the piece.

Choose $\Sigma$ containing the prime supports of the representative entries and put $U_\Sigma=\mathcal O_{K,\Sigma}^\times$. For $\mu=C^{-1}\lambda$ take
$$
 M=\mathbb Z^r\oplus U_\Sigma,\qquad
 \Psi(\lambda)=\big((s_j\mu_j)_{j\le r},(\mathbf a')^\lambda\big).
$$
The second factor is written multiplicatively and includes its torsion. If the original product is an $m$-th power, (5) forces $m\mid s_j\mu_j$ for every $j\le r$. Under this condition its ratio to the representative product is an $m$-th power, proving the desired equivalence because every root of a $\Sigma$-unit in $K$ is a $\Sigma$-unit. Equality to one forces all $\mu_j=0$ for $j\le r$, leaving the constant factors. Standard $S$-unit computation gives the presentation of $M$. Explicitly, find independent units of full logarithmic rank by enumeration and nonzero minors. A bounded fundamental parallelepiped for the resulting logarithmic sublattice gives a height bound on the missing representatives. Enumerate to this bound, adjoin the fixed entries and compute all relations by enumerating exact zero relations up to complementary rank, saturating and testing the remaining finite torsion. This completes the proof.

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. OpenAI, [Vojta's conjecture and strong Bombieri–Lang, Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271), preprint, 11 December 2026.
2. A. Kravatskiy, [Galois groups of specializations on semiabelian varieties](https://opensmallproblems.github.io/notes/semiabelian-specialization-galois-groups/), OpenSmallProblems, 15 December 2026, [Theorem 3, exact source](https://github.com/alexlegeartis/OpenSmallProblems/blob/c5f17815dd937ce6f2244aad7e1b1ac7997f1b26/results/number-theory/semiabelian-specialization-galois-groups/solution.md?plain=1#L43-L54).
3. A. Kravatskiy, [Valuation lattices on products of elliptic orbits](https://opensmallproblems.github.io/notes/elliptic-valuation-lattices/), OpenSmallProblems, 15 December 2026.
4. J. Włodarczyk, [Simple Hironaka resolution in characteristic zero](https://arxiv.org/pdf/math/0401401#page=2), Theorems 1.0.1 and 1.0.2.
5. M. Brion, [Some structure theorems for algebraic groups](https://www-fourier.univ-grenoble-alpes.fr/~mbrion/course_fin.pdf#page=19), Theorem 2.7.2.
6. J. S. Milne, [Abelian varieties](https://www.jmilne.org/math/xnotes/AVs.pdf#page=9), Corollary 6.6, Theorem 6.7 and Remark 6.9.
7. J. H. Silverman, [Generalized greatest common divisors, divisibility sequences, and Vojta's conjecture for blowups](https://arxiv.org/abs/math/0407415), Monatsh. Math. **145** (2005), 333–350.
8. D. Goel, [The elliptic Bugeaud–Corvaja–Zannier bound holds effectively](https://hexagonmath.org/pdf/2612.01095v1), Hexagon 2612.01095v1, 2026.
