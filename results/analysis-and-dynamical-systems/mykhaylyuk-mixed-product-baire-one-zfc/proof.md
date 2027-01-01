# A ZFC counterexample to Mykhaylyuk's Baire-one question (2022)

Note 2045. First published 27 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove in ZFC that two completely regular Hausdorff spaces can have the Baire-one property for every separately continuous real function on each square, while their mixed product fails it. This answers Mykhaylyuk's 2022 question negatively without the additional assumption in Osipov's earlier conditional answer: using the full algebraic coordinate dual to generate the weak topology permits continuous adaptive approximation cutoffs. The bounded-dual version is not resolved here.

Volodymyr Mykhaylyuk [3, Problem 42, p. 114, 7 January 2022] asks whether, for completely regular spaces $X,Y$, the first Baire class property for separately continuous real functions on both squares implies the same property on $X\times Y$. Here Baire class one means a pointwise limit of a sequence of continuous functions. The question is also [transcribed on MathOverflow](https://mathoverflow.net/questions/418032/separately-continuous-functions-of-the-first-baire-class). Osipov [4, Theorem 5.3] gave a conditional counterexample in November 2026 under $\mathfrak b>\omega_1$, where $\mathfrak b$ is the bounding number. His weak topology on $c_{00}(\omega_1)$ uses bounded coordinate coefficient families. We retain his graph, finite-coordinate and mixed-product mechanisms, but use the full algebraic coordinate dual and continuous argument-dependent cutoffs. This is a ZFC refinement of his earlier negative answer, not the first negative answer.

**Theorem 1.** Let $I=\omega_1$,

$$
 E=(c_{00}(I),\sigma(c_{00}(I),\mathbb R^I)),\qquad X=[-1,1]^I.
$$

Here $c_{00}(I)$ consists of the finitely supported real families and $X$ has its product topology. Both spaces are completely regular Hausdorff. Every separately continuous real-valued function on $E^2$ and on $X^2$ is Baire class one. The separately continuous pairing $h(x,a)=\sum_i x_i a_i$ is not Baire class one on $X\times E$.

**Proof.** We first characterize Baire-one functions on the weak space by finite-coordinate restrictions. The topology on $E$ is the weakest one making all coordinate functionals $L_c(a)=\sum_i c_i a_i$, $c\in\mathbb R^I$, continuous. The sum is finite and $c$ need not be bounded. The evaluation embedding into the product of real lines indexed by $c$ is injective (the coordinate functionals separate points), so complete regularity and the Hausdorff property follow. The finite-coordinate subspace $E_A$ of vectors supported in a finite set $A$ has its usual Euclidean topology: its coordinate maps are continuous, and conversely every $L_c$ restricts to a finite linear combination of coordinates, hence is continuous in the Euclidean topology. In particular the coordinate truncations $\pi_A:E\to E_A$ are continuous. For integers $R\ge1$ use the compact exact-support annuli

$$
 C(A,R)=\{a:\operatorname{supp}a=A,\quad 1/R\le|a_i|\le R\ (i\in A)\}.
$$

They cover the whole space as $A,R$ vary.

## Adaptive cutoff

Given arbitrary natural-number rates $r_{A,R}(n,D)$ for finite $A$, positive integer $R$ and $n,D\in\mathbb N$, extend by zero at $R=0$. We construct continuous functions $U_{n,D}:E\to[2,\infty)$ such that, for each fixed $A,R$, eventually in $n$,

$$
 U_{n,D}(a)\ge r_{A,R}(n,D)+2\qquad (a\in C(A,R),\ D\in\mathbb N).                 \tag{1}
$$

Choose distinct labels $t_i\in(0,1)$ for $i\in I$; this is possible since $\aleph_1\le 2^{\aleph_0}$. For each $\beta\in I$ the finite subsets of $[0,\beta]$, paired with a nonnegative integer radius, form a countable set. Fix an injective code into $\mathbb N$ for these pairs, and take $W_\beta(n,D)$ as the maximum of $1$ and the rates at pairs with code at most $n$. Define

$$
 U_{n,D}(a)=2+\max_{0\le R\le n}r_{\varnothing,R}(n,D)+
 n\sum_{j=0}^n\left|\sum_i t_i^jW_i(n,D)a_i\right|.                       \tag{2}
$$

The maxima are over finite sets; including the zero-radius term makes the empty window harmless. The inner sums are continuous functionals of the full dual, even with unbounded coefficients. Empty support is handled by the middle term.

For $A\ne\varnothing$ put $\beta=\max A$. There is a polynomial $p(s)=\sum_{j<J}p_js^j$ which equals $1$ at $t_\beta$ and $0$ at the remaining $t_i$, $i\in A$: take the product of the linear factors normalized at $t_\beta$. For $b=(b_i)_{i\in A}$, the identity $b_\beta=\sum_{j<J}p_j\sum_{i\in A}t_i^jb_i$ gives

$$
 |b_\beta|\le C\sum_{j<J}\left|\sum_{i\in A}t_i^j b_i\right|,
 \qquad C=1+\sum_{j<J}|p_j|.
$$

Apply this inequality to $b_i=W_i(n,D)a_i$. For $a\in C(A,R)$ it gives $W_\beta(n,D)\le RC\sum_{j<J}|L_{t^jW}(a)|$, where $t^jW$ is the family $(t_i^jW_i(n,D))_{i\in I}$. Once $n\ge\max(J,RC)$ and the pair $(A,R)$ has entered the code window at $\beta$, the last term of (2) is at least $r_{A,R}(n,D)$. All these restrictions on $n$ are independent of $D$ and $a$. This proves (1).

We shall interpolate continuous functions $F_k$ at a continuous cutoff $U\ge2$ using

$$
 {\cal I}(F,U)(a)=\sum_{k\ge0}F_k(a)\max(0,1-|U(a)-k|).
$$

The sum is locally finite by continuity of $U$, hence continuous. Writing $k=\lfloor U(a)\rfloor$, it is the convex combination $(k+1-U(a))F_k(a)+(U(a)-k)F_{k+1}(a)$. In particular, if $U(a)\ge r+2$ and $|F_j(a)-b|\le\varepsilon$ for all integers $j\ge r$, then $|{\cal I}(F,U)(a)-b|\le\varepsilon$.

## Finite-coordinate criterion

A function $f:E\to\mathbb R$ is Baire one if and only if every restriction $f|_{E_A}$ is Baire one. We first construct continuous approximants to algebraic polynomials, uniformly on every fixed annulus.

Every monomial of degree $d+1$ can be written with its largest coordinate $\beta$ as first factor, followed by $d$ coordinates at most $\beta$, allowing repetitions and the empty word for $d=0$. Collect coefficients in this representation: an arbitrary homogeneous algebraic polynomial is

$$
 H_dc(a)=\sum_{\beta\in\operatorname{supp}a}a_\beta
 \sum_{v\in(\operatorname{supp}a\cap[0,\beta])^d}
 c(\beta,v)\prod_{j=1}^d a_{v_j}.
$$

Each inner sum is finite. The representation covers diagonal restrictions of any algebraic multilinear form, by grouping its finitely many ordered terms on each finite support; for a given normalized word there are only finitely many ordered terms that can be rearranged to it. Conversely arbitrary coefficients define such a polynomial. A general finite-degree polynomial is a constant plus finitely many $H_dc$'s.

At each $\beta$ the tuples of $d$ coordinates at most $\beta$ are countable. Fix an injective code and enumerate those tuples by natural numbers, assigning coefficient zero and arbitrary fallback coordinates (for example $\beta$ in each slot) to an unused code. The resulting graph pieces take the form

$$
 G_k(a)=\sum_{\beta\in\operatorname{supp}a} a_\beta w_k(\beta)
             \prod_{j=1}^d a_{\gamma_{k,j}(\beta)}.
$$

For every finite $A$, the finite sum $S_n=\sum_{k<n}G_k$ equals $H_dc$ on vectors with support $A$ for all sufficiently large $n$: only the finitely many codes of tuples entirely contained in $A$ and with $\beta\in A$ can have nonzero contributions. Unused codes contribute zero.

For a fixed graph piece, define $K_m(s,t)=(1-(s-t)^2)^m$. On distinct labels in $(0,1)$ it tends to zero, and on equal labels it equals one. Since $1-(s-t)^2=(1-s^2)+2st-t^2$, every $K_m$ is a finite sum $\sum_\ell u_\ell(s)v_\ell(t)$ of separated products. Replace each coordinate $a_{\gamma_{k,j}(\beta)}$ in $G_k$ by $\sum_i a_i K_m(t_i,t_{\gamma_{k,j}(\beta)})$. The resulting $G_{k,m}$ is continuous on $E$: a choice of one kernel term $\ell_j$ for each factor gives the product $L_\omega(a)\prod_j L_{u_{\ell_j}\circ t}(a)$, with $\omega(\beta)=w_k(\beta)\prod_j v_{\ell_j}(t_{\gamma_{k,j}(\beta)})$. All coefficient families belong to the full dual, so finite summation preserves continuity. On a given finite support $A$ only finitely many coefficients occur, and they converge to their Kronecker-delta counterparts. Since all coordinates are bounded on $C(A,R)$, this convergence is uniform on the annulus. Equivalently, the finite polynomial in the coordinates and the kernel entries is continuous on the compact coordinate box, with the kernel entries converging.

For fixed $n$, the finite sums $S_{n,m}=\sum_{k<n}G_{k,m}$ approach $S_n$ uniformly on every fixed annulus. For each $A,R,n$ choose a threshold $r_{A,R}(n)$ for error at most $1/(n+1)$ for all $m\ge r_{A,R}(n)$. Apply (1), ignoring $D$, and interpolate $S_{n,m}$ with the resulting $U_n$. On each fixed annulus, for sufficiently large $n$, it approximates $S_n=H_dc$ to $1/(n+1)$. Continuity and finite summation yield continuous functions approximating every finite-degree algebraic polynomial uniformly on each fixed exact-support annulus. These interpolants need not be polynomials or multilinear maps. The polynomial kernel and deterministic interpolation here replace the trigonometric kernel and numerical simultaneous cutoff in [4, Lemma 2.1 and Corollary 2.2].

Now assume the local Baire-one hypothesis for $f$. For each finite set $A$ write

$$
 f_A(a)=\sum_{B\subseteq A}(-1)^{|A|-|B|}f(\pi_Ba).
$$

On $E_A$ this is Baire one; it uses only the $A$-coordinates even for general $a\in E$. Also $f_\varnothing=f(0)$, and finite inclusion-exclusion gives $f(a)=\sum_{A\subseteq\operatorname{supp}a}f_A(a)$.

More explicitly, on the finite Euclidean coordinate chart of $A$, approximate the continuous terms in a Baire-one approximation to $f|_{E_A}$ by ordinary polynomials $q_{A,n}$ within $1/(n+1)$ on the box $[-n-1,n+1]^A$, using the classical multivariate Weierstrass theorem [1, Theorem 0.0.1, p. 1] (as in [4, proof of Theorem 3.1]). In the displayed max-first representation, choose one occurrence of the largest index of every nonconstant monomial, order the remaining factors into a tuple (repetitions allowed), and set unused coefficients to zero; its index $d$ is one less than its total degree. Thus a bound $D$ on the total degree gives the finite sum over $d<D$. Then $q_{A,n}$ tends pointwise to $f|_{E_A}$. For nonempty $A$ put

$$
 p_{A,n}(a)=\sum_{B\subseteq A}(-1)^{|A|-|B|}q_{A,n}(\pi_Ba).
$$

A monomial of $q_{A,n}$ with coordinate set $C\subseteq A$ survives in $q_{A,n}(\pi_Ba)$ precisely when $C\subseteq B$. The signed sum over these $B$'s equals $1$ if $C=A$, and otherwise $0$, by pairing subsets differing in one coordinate in $A\setminus C$. Thus every remaining monomial includes all coordinates of $A$, and the constant is canceled. For every fixed $a$, the preceding finite sum converges to $f_A(a)$, since it only evaluates the polynomial at finitely many coordinate truncations. Put $p_{\varnothing,n}=f(0)$.

The supported polynomials may have different degrees for different $A,n$, with degree zero assigned to the zero polynomial; this is why a second degree cutoff is necessary. Write $p_{A,n}^{\le D}$ for the polynomial obtained by retaining just the monomials of total degree at most $D$. For $n,D\in\mathbb N$, take

$$
 P_{n,D}(a)= f(0)+\sum_{\substack{A\subseteq I\text{ finite}\\A\ne\varnothing}}
       p_{A,n}^{\le D}(a).
$$

Only subsets of $\operatorname{supp}a$ contribute. To see that this is a single algebraic polynomial of degree at most $D$, give each normalized word the coefficient from the corresponding $p_{A,n}$, where $A$ is its set of letters. There is only one possible $A$ for each word.

For each $n,D$ we now have continuous $Q_{n,D,m}$ tending uniformly to $P_{n,D}$ on each fixed annulus. Choose the respective thresholds $r_{A,R}(n,D)$ for error at most $1/(n+1)$. Apply (1) and form $H_{n,D}={\cal I}((Q_{n,D,m})_m,U_{n,D})$. For each fixed annulus, eventually in $n$ these satisfy $|H_{n,D}(a)-P_{n,D}(a)|\le 1/(n+1)$ simultaneously for every $D$.

Apply (1) a second time, now to the maximum degree of the finitely many $p_{B,n}$ with $B\subseteq A$, independent of the previous cutoff. Let $V_n$ be the resulting continuous cutoff and put $F_n={\cal I}((H_{n,D})_D,V_n)$. For fixed $a$ of support $S$ and a radius $R$ for its annulus, eventually in $n$ every selected degree includes all monomials of every $p_{A,n}$ with $A\subseteq S$. Both selected $P_{n,D}(a)$'s equal $\sum_{A\subseteq S}p_{A,n}(a)$. Since the approximation error is uniform over $D$, interpolation gives

$$
 |F_n(a)-\sum_{A\subseteq S}p_{A,n}(a)|\le 1/(n+1).
$$

The sum tends to $f(a)$ by finite inclusion-exclusion. Each $F_n$ is continuous. Necessity of the local Baire-one condition follows from continuity of the coordinate embeddings. This proves the criterion.

## The squares

By Osipov's unconditional theorem [4, Lemma 4.1, p. 5], a separately continuous real function on a product with one metrizable factor is Baire one. Identify $E^2$ with $E$ by splitting the finitely supported coordinates into two copies of $I$ (the infinite cardinal $\aleph_1+\aleph_1=\aleph_1$). This is a homeomorphism for the full weak topologies: all algebraic linear maps between the finite-support vector spaces are continuous in these topologies, since every composition with a coordinate linear functional is again an algebraic coordinate functional; in particular this holds for the splitting and its inverse. Let $H:E\to E^2$ denote this homeomorphism. If $f$ is separately continuous on $E^2$, for every finite-coordinate chart $e_A:\mathbb R^A\to E$ the function

$$
 (x,y)\longmapsto f((H(e_A(x)))_1,(H(e_A(y)))_2)
$$

is separately continuous on the product of two finite Euclidean spaces. By the metric-factor result it is Baire one, and restricting to its continuous diagonal shows $f\circ H\circ e_A$ is Baire one. The finite-coordinate criterion gives $f\circ H$, hence $f$, Baire one.

The cube $X$ is compact Hausdorff, completely regular, separable and not second countable. Its separability follows from the unconditional result of Osipov [4, Lemma 5.2, p. 6]: using the labels $t_i$, evaluate each rational-coefficient polynomial and clip its values to the interval. These form a countable dense set: interpolate the finitely many prescribed values by a real polynomial, approximate its coefficients by rationals, and clip. Non-second-countability also follows because the points with value $1$ at exactly one coordinate and $0$ elsewhere form an uncountable discrete subspace, whereas a discrete subspace of a second-countable space is countable. In particular $X$ is not metrizable (a compact metrizable space is second countable).
For separately continuous $f:X^2\to\mathbb R$, choose a countable dense $D\subset X$. The continuous map $q(y)=(f(d,y))_{d\in D}$ has compact metrizable image $M$. Equality of images implies equality of the corresponding sections for all $x$, by continuity and density. Thus $f(x,y)=F(x,q(y))$ for a well-defined separately continuous $F$ on $X\times M$; continuity in the second variable uses that $q$ is a quotient map (compact domain, Hausdorff image). Applying the metric-factor result and pulling back proves $f$ Baire one. This is the unconditional argument of [4, Lemma 4.3].

## The mixed product

The full weak space $E$ satisfies the countable chain condition (CCC): every pairwise disjoint family of nonempty open sets is countable. As in Osipov [4, Lemma 5.1], choose a Hamel basis ${\cal B}$ of $\mathbb R^I$. The map $J(a)=(L_b(a))_{b\in{\cal B}}$ into $\mathbb R^{\cal B}$ induces exactly the topology on $E$, since every coordinate functional $L_c$ is a finite linear combination of those indexed by the basis; it is injective because all $L_c$'s separate points. Its image is dense: finitely many distinct basis elements give linearly independent functionals on $c_{00}(I)$. Their joint map to the corresponding finite real product is surjective, since otherwise a nonzero linear functional on that finite product would annihilate the image, contradicting linear independence (which can also be checked by evaluation at each coordinate unit vector). Every nonempty basic cylinder therefore meets $J(E)$. A product of real lines has CCC by the standard theorem for arbitrary products of separable spaces [2, Corollary 2.6, p. 5]. A dense subspace inherits CCC: a nonempty disjoint open family in the subspace lifts to open sets in the product; a nonempty intersection of any two lifted sets would meet the dense image. Hence the lifted sets are pairwise disjoint, and the original family is countable.

The pairing $h(x,a)=L_x(a)$ is separately continuous: its second-coordinate sections are full-dual functionals, and its first-coordinate sections finite linear combinations of coordinate projections. Suppose $h_n$ are continuous and converge pointwise to $h$. Compactness of $X$ makes $T_n:E\to C(X)$, $T_n(a)=h_n(\cdot,a)$, continuous for the sup norm (the compact-open topology): at a fixed $a_0$, joint continuity makes $|h_n(x,a)-h_n(x,a_0)|<\varepsilon$ on product neighborhoods of each $(x,a_0)$. Finitely many first-coordinate neighborhoods cover $X$; intersect their second-coordinate neighborhoods. Its image is CCC, since it is a continuous image of $E$; a CCC metric space is separable (for each positive integer $k$, take a maximal $1/k$-separated set, countable by disjoint smaller balls; their countable union is dense). Choose a countable dense subset in each image $T_n(E)$. Their countable union separates points of $X$: if two points have the same evaluations in every such subset, continuity of evaluation in sup norm implies equal evaluations on every $T_n(E)$; pointwise convergence then implies $h(x,a)=h(y,a)$ for all $a$, hence $x=y$ by unit coordinate vectors. The continuous map from the compact cube into the countable product of real lines indexed by those dense functions is therefore injective, so a homeomorphism onto its image. This would make $X$ second countable, a contradiction. This proves the theorem.

$\square$

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9b8441859fec4a037905c0830e7b70a0222d3220/results/analysis-and-dynamical-systems/mykhaylyuk-mixed-product-baire-one-zfc/lean) uses the actual full weak topology on finitely supported real vectors, the actual index of cardinality $\aleph_1$, the compact cube and the pointwise limit of continuous functions definition of Baire one. The adaptive cutoff, graph approximation, finite-coordinate criterion, both square reductions and mixed-product obstruction are verified in this model. Four unconditional established results are explicit theorem premises: ordinary finite-dimensional polynomial approximation on a compact box [1, Theorem 0.0.1], the metrizable-factor theorem and separability of the cube [4, Lemmas 4.1 and 5.2], and the countable chain condition for arbitrary products of real lines [2, Corollary 2.6]. Their use is specified above; the conditional theorem of Osipov is not assumed. No bounding-number or other additional set-theoretic hypothesis is used. All twenty-four modules were independently replayed and the thirty-seven Main axiom reports contain only standard Lean axioms, with these four results as typed premises.

## AI Usage

OpenAI Dot developed the full-dual adaptive-cutoff refinement of Osipov's argument, refined its exposition and led the formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Independent AI review covered the sources, priority, proof, formal correspondence and replay. No human peer review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/22b70e8e1ece99f6468865f2361f247bb5c7ebe3/results/analysis-and-dynamical-systems/mykhaylyuk-mixed-product-baire-one-zfc/note.pdf) used a Vandermonde estimate and a trigonometric kernel. The present proof uses Lagrange isolation and a polynomial kernel, truncates individual monomials, and makes the square reduction and formal verification explicit. The answer and the distinction from the bounded-dual case are unchanged.

## References

[1] Paul Garrett. [S. Bernstein’s proof of Weierstraß’ approximation theorem](https://www-users.cse.umn.edu/~garrett/m/mfms/notes_c/weierstrass_bernstein.pdf). Lecture notes, 2011.

[2] Ivan Khatchatourian. [The countable chain condition in products](https://www.math.utoronto.ca/ivan/mat327/docs/other/ccc_products.pdf). Lecture notes, 2018.

[3] Volodymyr Mykhaylyuk. [Problem 42](https://www.math.lviv.ua/szkocka/images/3/image114.jpg). Lviv Scottish Book, volume 3, p. 114, 2022.

[4] Alexander V. Osipov. On Separately Continuous Functions of the First Baire Class on Squares and Mixed Products: A Conditional Negative Answer to Mykhaylyuk’s Problem 42, 2026. [arXiv:2611.01818v1](https://arxiv.org/abs/2611.01818v1)
