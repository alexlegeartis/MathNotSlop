# Mykhaylyuk 2022 Lviv Problem 42: ZFC counterexample

**Scope:** ZFC refinement of Alexander V. Osipov’s November 2026 conditional counterexample; not the first negative answer.

## Original question and previous work

Volodymyr Mykhaylyuk, 7 January 2022, Lviv Scottish Book, volume 3, p. 114, Problem 42. The official MathOverflow transcription (by Lviv Scottish Book) is https://mathoverflow.net/questions/418032/separately-continuous-functions-of-the-first-baire-class . It asks if two completely regular spaces X,Y such that all separately continuous real-valued functions on each of X² and Y² are Baire class one must also have this property on X×Y.

Previous work: A. V. Osipov, *On Separately Continuous Functions of the First Baire Class on Squares and Mixed Products: A Conditional Negative Answer to Mykhaylyuk's Problem 42*, arXiv:2611.01818v1, 1 November 2026, https://arxiv.org/html/2611.01818v1 . The author's MathOverflow answer posted 13 November 2026 explicitly assumes b>omega_1, where b is the bounding number. Osipov's construction uses [-1,1]^omega_1 and (c00(omega_1), sigma(c00, ell-infinity)); Lemma 2.1 gives graph decomposition and a finite-rank trigonometric kernel for approximating algebraic multilinear forms, and Theorem 3.1 gives a Baire-one criterion for finite-coordinate restrictions. The square and mixed-product arguments in Sections 4–5 are the exact inspiration and reused here. His paper needs b>omega_1 three times to choose universal numerical approximation cutoffs. The new mechanism below uses the strictly finer **full algebraic weak dual**, unbounded linear functionals, and cutoffs that depend continuously on the argument, rather than a global sequence. We do not assert the bounded-dual version in ZFC, nor polynomial approximants as in his stronger approximation lemma.

## Theorem

Let I=omega_1, V=c00(I), E=(V,sigma(V,R^I)), and X=[-1,1]^I with its product topology. Then all separately continuous real functions on E² and X² are Baire class one, but the canonical pairing h(x,a)=sum_{alpha in I} x_alpha a_alpha is separately continuous and not Baire one on X×E. These are completely regular Hausdorff spaces, all within ZFC.

### 1. Adaptive domination lemma

For a finite A ⊂ I, E_A consists of vectors supported in A. For R a positive integer let C(A,R) be the Euclidean compact subset of E_A whose coordinates satisfy 1/R ≤ |a_alpha| ≤ R for every alpha ∈ A, so the support is exactly A. Let C(empty,R)={0}. Each a lies in at least one of these compact annuli. This exact-support restriction is important; we do not claim uniformity across all coordinate hyperplanes with vanishing nonzero entries.

Given any positive integer-valued rates r_(A,R)(n,d) for each finite A, each R,n≥1 and arbitrary auxiliary index d, there exist continuous functions U_(n,d):E→[2,infinity) such that, for each fixed A,R, eventually as n→infinity,
  floor U_(n,d)(a) ≥ r_(A,R)(n,d) for all a∈C(A,R) and every d.
The threshold n may depend on A,R but not d or a. This statement has no hypothesis on the collection of functions r.

To construct these functions, choose distinct t_alpha ∈ (0,1), alpha<omega_1. This is possible in ZFC. For each alpha enumerate the countable set of nonempty finite A contained in alpha+1 and R≥1 as a sequence (allow repeats if needed). Put W_alpha(n,d) equal to the maximum of 1 and rates r_(A,R)(n,d) for its first n pairs. Let
  U_(n,d)(a)=2+max_{1≤R≤n}r_(empty,R)(n,d)
    + n max_{0≤j≤n} | sum_alpha t_alpha^j W_alpha(n,d) a_alpha |.
All sums are finite for each a; each is a full-dual continuous linear functional, even when W is unbounded on I. Hence U is continuous. For nonempty A, m=|A|, the square Vandermonde matrix V_A=(t_alpha^j)_(0≤j<m, alpha∈A) is invertible. Let alpha*=max A. Then for n≥m−1,
  max_{j≤n}| sum_alpha t_alpha^j W_alpha a_alpha |
   ≥ ||V_A^{-1}||_infinity^{-1} max_{alpha∈A}|W_alpha a_alpha|
   ≥ W_alpha*(n,d)/(R||V_A^{-1}||_infinity).
Once n includes the enumerated pair (A,R), W_alpha*≥r_(A,R)(n,d). Once n≥R||V_A^{-1}||_infinity, the last summand is at least this rate. For the empty support the constant handles all R≤n. This proves the claimed simultaneous domination.

For a sequence of continuous functions F_k:E→R indexed by positive integers k, and continuous U:E→[2,infinity), define
  Interp(F,U)(a)=(floor U+1−U)F_(floor U)(a)+(U−floor U)F_(floor U+1)(a).
This is continuous: equivalently sum over k≥1 of F_k(a) max(0,1−|U(a)−k|), a locally finite family (continuity of U bounds it near every a). At integer U the two adjacent interval formulas agree. If both selected indices are past an approximation threshold, their convex combination has the same error bound.

### 2. Every finite-degree algebraic polynomial has continuous approximants uniformly on each fixed annulus

Here an algebraic polynomial is a finite sum of diagonal restrictions of algebraic multilinear forms; coefficients of arbitrary real magnitude and without any countability support constraint are allowed, because each argument has finite support. Its restriction to each finite-dimensional E_A is an ordinary polynomial.

Adapt Osipov Lemma 2.1: for any algebraic d-linear form B on V, write it as sum over d-tuples of ordinals with coefficients c_(alpha_1,...,alpha_d). Partition these tuples into countably many classes determined by the position p of the first largest ordinal beta, and enumeration indices of all other coordinates inside the countable initial segment beta+1. For a fixed class, the corresponding graph form is
  G(a^1,...,a^d)=sum_{beta in D} w_beta a^p_beta product_(j≠p) a^j_(gamma_j(beta)),
where gamma_p(beta)=beta and each gamma_j(beta)≤beta. Each class contributes at most one tuple for each beta. For d=1 the form is already full-dual continuous.

Use K_m(s,t)=cos^(2m)(pi(s−t)), which converges to the Kronecker delta on the distinct points t_alpha. Each K_m has a finite separable expansion sum_l u_l(s)v_l(t), by cosine subtraction and binomial expansion (or Fourier expansion). Set
  G_m(a^1,...,a^d)=sum_{beta∈D} w_beta a^p_beta product_(j≠p)
       (sum_alpha a^j_alpha K_m(t_alpha,t_(gamma_j(beta)))).
Expanding the product in finite rank expresses this as a finite sum of products of linear functionals: on slots j≠p coefficients u_l(t_alpha), on slot p coefficients 1_D(beta)w_beta product_(j≠p)v_l(t_(gamma_j(beta))). They are all continuous in the full-dual weak topology, with no truncation of w needed. For any fixed finite supports A_j, coefficientwise convergence of G_m to G on the finite-dimensional product implies uniform convergence on compact subsets, because only finitely many monomials occur.

For a finite-degree polynomial P, include its constant and countable graph pieces from each of its finitely many degrees, using diagonal arguments. Enumerate these into G_1,G_2,... (with zeros appended if finite). Let S_n be the sum of first n graph pieces plus constant; on each fixed E_A, S_n=P identically for all sufficiently large n, since only finitely many tuples can contribute and each is in one piece. Let S_(n,m) be the analogous sum of continuous finite-rank approximants. For fixed n,A,R there is r_(A,R)(n) such that sup_(a∈C(A,R)) |S_(n,m)(a)−S_n(a)|≤1/n for all m≥r_(A,R)(n), by the uniform convergence just proved. Select m continuously by §1: define Q_n=Interp((S_(n,m))_(m≥1), U_n). For every fixed A,R, for all sufficiently large n, both selected indices have the needed error on that annulus and S_n=P there. Therefore sup_C |Q_n−P|≤1/n eventually. Each Q_n is continuous. This is weaker than Osipov's polynomial approximation on all finite-coordinate compacts, but enough for the Baire-one criterion.

### 3. Finite-coordinate criterion in ZFC

Claim: f:E→R is Baire one iff f|E_A is Baire one for every finite A. Necessity follows by restriction. Assume the latter. For a∈E_A, define the Mobius component
  f_A(a)=sum_(B⊂A) (−1)^(|A\B|) f(pi_B a).
It is Baire one, as finite sums of pullbacks of the Baire-one restrictions by continuous linear projections. It vanishes if any coordinate in A is zero, by pair cancellation; f_empty=f(0). For every a with support S,
  f(a)=sum_(A⊂S) f_A(pi_A a).
For each finite A, choose continuous real functions converging pointwise to f_A, and approximate their n-th member by an ordinary polynomial q_(A,n) uniformly within 1/n on [-n,n]^A, by Stone–Weierstrass. Thus q_(A,n)→f_A pointwise. Apply the same Mobius operator to q_(A,n), obtaining p_(A,n) in which every monomial contains every coordinate of A, and p_(A,n)→f_A pointwise. In particular, if A not contained in supp a, p_(A,n)(pi_A a)=0. Use p_empty,n=f(0).

For positive integers n,D define the formal finite-degree algebraic polynomial
  P_(n,D)(a)=sum_(A finite, deg p_(A,n)≤D) p_(A,n)(pi_A a).
Indeed, every nonconstant monomial has degree at most D, and at each a only subsets of its finite support contribute. For each fixed (n,D), §2 supplies continuous Q_(n,D,m) approximating P_(n,D) uniformly on every fixed annulus as m→infinity. Given n,A,R,D, choose r_(A,R)(n,D) so for all m≥r,
  sup_(a∈C(A,R))|Q_(n,D,m)(a)−P_(n,D)(a)|≤1/n.
Now §1 with auxiliary d=D gives a single family of continuous selectors U_(n,D) whose eventual domination on an annulus is uniform in D. Thus
  H_(n,D)=Interp((Q_(n,D,m))_(m≥1), U_(n,D))
is continuous for each n,D and, for every fixed C(A,R), eventually
  sup_(a∈C(A,R)) |H_(n,D)(a)−P_(n,D)(a)|≤1/n simultaneously for every D.

Finally apply §1 to the rates s_(A,R)(n)=max(1,max_(B⊂A) deg p_(B,n)), obtaining a continuous degree selector V_n. Define F_n=Interp((H_(n,D))_(D≥1), V_n). For any fixed a with support A choose R with a∈C(A,R). For all sufficiently large n, both degree indices have D≥s_(A,R)(n). Consequently both selected P_(n,D)(a) equal the same finite sum over all B⊂A. Their H approximants have error ≤1/n uniformly in D, so
  |F_n(a)−sum_(B⊂A)p_(B,n)(pi_B a)|≤1/n.
The finite sum tends to f(a). Each F_n is continuous and F_n→f pointwise on E. This completes the criterion without a cardinal invariant assumption. The uniformity in D before using V_n is essential; a pointwise-in-D diagonal argument would not suffice.

### 4. Both squares have the required property

A general basic lemma: if M is a metrizable space and Z an arbitrary topological space, every separately continuous real-valued f on Z×M is Baire one. For each n choose a locally finite partition of unity subordinate to a locally finite open refinement of the cover of M by balls of radius 1/n (metric paracompactness). For each partition term select a representative y_j in its nonempty supporting cover element. The functions g_n(z,y)=sum_j ψ_j(y) f(z,y_j) are jointly continuous by local finiteness. For any fixed (z,y), all active y_j are within 2/n of y, so continuity of f(z, ·) gives g_n→f pointwise.

A bijection between I disjoint union I and I induces a linear homeomorphism E×E≅E: the full algebraic dual of the two-factor product is exactly pairs of arbitrary coordinate sequences and the two weak topologies agree (each sum of the two continuous linear functionals is continuous; conversely each of the separate coordinate functionals is a full-dual one). Given SC f:E²→R, its restrictions to all finite-dimensional coordinate products are separately continuous with a metrizable factor, hence Baire one. Under the interleaving homeomorphism this supplies every finite-coordinate restriction, so §3 proves f Baire one.

The cube X is compact Hausdorff by Tychonoff. It is separable: embed I as distinct t_alpha in (0,1); the countable family x_alpha=clip(p(t_alpha),−1,1) of rational-coefficient polynomial evaluations is dense because real interpolation on a fixed finite set of distinct points exactly prescribes arbitrary coordinates there, and rational coefficients approximate finite real coefficients. It is not metrizable: if a countable local base at the zero vector existed, refine each base element by a basic product neighborhood of zero. Their finite active coordinate sets have countable union, omitting some alpha, so every refined neighborhood contains a vector with x_alpha=1, impossible for a local base inside |x_alpha|<1/2.

For SC f:X²→R, take countable dense D⊂X and continuous map q(y)=(f(d,y))_(d∈D) into R^D. The image M=q(X) is compact metrizable. If q(y)=q(y'), equality f(d,y)=f(d,y') on D and continuity of the first variable show equality for all x. Thus f(x,y)=F(x,q(y)) for well-defined F. For fixed y-image, x↦F(x,q(y)) is continuous. For fixed x, continuity of F(x, ·) follows from continuity of f(x, ·) and the quotient map q (continuous surjection compact→Hausdorff). Hence F separately continuous with metrizable factor, Baire one by lemma. Its composition with (id,q) proves f Baire one. This is exactly Osipov's metric-factor argument.

### 5. ccc and the mixed-product obstruction

E is ccc. Indeed choose a Hamel basis H of the full dual V*=R^I, and map a↦(L(a))_(L∈H) into R^H. All full-dual functionals are finite linear combinations of basis elements, so this is a topological embedding (the dual separates points). Its image is dense: for any finite distinct basis elements L_1,...,L_k, the map a↦(L_1(a),...,L_k(a)) is onto R^k, otherwise a nontrivial linear functional annihilating the proper image subspace would contradict independence. The product R^H is ccc by Delta-system lemma: from any uncountable proposed disjoint open family choose nonempty basic boxes then an uncountable delta-system of finite active coordinate sets and common rational interval constraints on its finite root; two boxes are compatible and intersect. A dense subspace of a ccc space is ccc, since disjoint relatively open subsets extend to open subsets whose overlap would contain a point of the dense subspace.

The pairing h(x,a)=sum_alpha x_alpha a_alpha is separately continuous: fixed a uses only finitely many coordinate maps of the cube; fixed x is a full-dual linear functional on E.

Suppose h_n:X×E→R jointly continuous with h_n→h pointwise. Let T_n(a)=h_n(·,a)∈C(X) with sup norm. Each T_n is norm continuous: for fixed a and epsilon>0, apply continuity of (x,b)↦h_n(x,b)−h_n(x,a) at every (x,a); finitely many x-neighborhoods cover compact X and the intersection of corresponding b-neighborhoods makes the sup norm <epsilon. Thus T_n(E) is ccc as a continuous image of E, and a ccc metric space is separable (for each radius choose countable maximal disjoint balls, or a maximal separated set). Choose countably many norm-dense functions in each T_n(E); their union F is countable. This set separates points of X: for x≠y choose alpha with x_alpha≠y_alpha and a=e_alpha. Since h_n(x,a)→x_alpha and h_n(y,a)→y_alpha, for some n these values differ. A sufficiently close sup norm approximant from the dense subset of T_n(E) also distinguishes x,y. Then the evaluation map of compact X into R^F is a continuous injection into a Hausdorff metrizable product, hence a homeomorphism onto its image. This contradicts nonmetrizability. Therefore h is not Baire one.

All the theorem is within ZFC. The topology E differs from the original bounded-dual construction; its finer nature does not defeat the obstruction because it remains ccc by full-dual algebraic independence. Adaptive selection gives the needed topological Baire-one criterion, not the stronger statement that each multilinear B admits a single sequence of continuous multilinear approximants. Zero polynomials may be assigned degree zero. Each finite coordinate subspace carries the Euclidean topology, because every algebraic linear functional restricts to a finite-dimensional linear functional and the coordinate functionals are included.


## AI usage and review

Research led by OpenAI Dot. Independent mathematical and primary-source review by another OpenAI Dot subagent. No human or Lean verification is claimed.
