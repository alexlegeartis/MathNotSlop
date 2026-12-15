# Poonen’s Question on Smooth Hypersurfaces (2007)

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)** This is separate from the unconditional §12(i) dimension-increase construction. The arithmetic input for this note is the fixed-field truncated logarithmic Vojta inequality, supplied by the pinned effective Theorem A cited below. The remaining argument is classical algebraic geometry and the explicit construction given here; there is no new Lean formalization. No assertion about decidability of Hilbert's tenth problem over a number field is made.

## Result

Fix a number field $k$. Assuming the fixed-field truncated logarithmic Vojta inequality, existence of a $k$-rational point on arbitrary $k$-varieties is Turing-equivalent to existence on smooth, projective, geometrically integral hypersurfaces in ordinary projective space. In particular, the effective Vojta Theorem A of [OpenAI, pinned release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) is more than the needed input to answer Poonen's [§12(iii), JEMS 11 (2009), p. 542](https://ems.press/content/serial-article-files/31670?nt=1#page=14), asked in [§11(iii) of the 2007 original](https://arxiv.org/pdf/0712.1782v1#page=10).

In fact, for any smooth projective geometrically integral $X/k$, embed $X$ in some $\mathbb P^N_k$ with $N\geq\max(2,2\dim X+1)$. There is a computable sequence of smooth projective geometrically integral hypersurfaces $Y_j\subset\mathbb P^N_k$ containing $X$, with $Y_j(k)=X(k)$ for every sufficiently large $j$. This is eventual equality of point sets in the same ambient space, not a morphism $Y_j\to X$.

## 1. Large-exponent diagonal rigidity

Use absolute logarithmic heights. We use the following specialization of Theorem A: for a smooth projective $W/k$, a reduced geometric simple-normal-crossings divisor $D$, an ample divisor $A$, and $\epsilon>0$, there is a proper closed subset and a constant such that off the subset
$$
h_{K_W+D}(P) \le N_D^{(1)}(P)+\epsilon h_A(P)+O(1), \qquad P\in W(k)\setminus D.
$$
The field discriminant is constant over $k$, and deleting finitely many places from the truncated count changes it by $O(1)$.

**Lemma 1.** Fix nonzero $c_1,\ldots,c_s\in k$. For all sufficiently large integers $e$, each nonempty inclusion-minimal zero subsum of $\sum_i c_i t_i^e$, with $t_i\in k$ and only nonzero terms used in the subsum, has the ratios of its coordinates in $\mu(k)$.

**Proof.** Work with one possible support $I$ of such a subsum. It is enough to work on the open subset $U$ of the hyperplane $\sum_{i\in I}c_i u_i=0$ in the coordinate torus $T\subset\mathbb P^{|I|-1}_k$ obtained by deleting all proper subsum hyperplanes. A point induced by the subsum is $P=[t_i^e]_{i\in I}\in U(k)$.

Any geometrically integral $V$ closed in $U$ has finite stabilizer for its closure $V_T$ in the torus. Indeed, were a positive-dimensional subtorus $S$ to stabilize $V_T$, let $u\in V(\bar k)$ and fix $i_0\in I$. Apply the hyperplane equation to $s u$ for $s\in S(\bar k)$. This is a linear combination of the characters $u_i/u_{i_0}$ restricted to $S$, with coefficients $c_i(u_i/u_{i_0})(u)$. Distinct characters are linearly independent. They give at least two character classes, since on $T$ the coordinate ratios jointly separate points. Each class gives a proper vanishing subsum at $u$, a contradiction. This verifies the finite-stabilizer hypothesis for all closed subvarieties met in the subsequent induction, not just the initial hyperplane.

Write $\bar V$ for the projective closure. Take a projective resolution $\rho:W\to\bar V$ with $D=(\rho^{-1}(\bar V\setminus V_T))_{\mathrm{red}}$ a geometric simple-normal-crossings divisor. By [Abramovich, *Subvarieties of semiabelian varieties*, 1994, Theorem 3](https://www.numdam.org/item/CM_1994__90_1_37_0.pdf#page=3), $K_W+D$ is big. Here the boundary is exactly the pullback of the torus boundary: the definition of regular/logarithmic tensors in §2.1.4 and Definitions 1–2, p. 46, makes them regular along divisors centered in $V_T$, so there is no need to add resolution divisors centered in the torus. This point matters for the truncated count.

By the bigness criterion, $m(K_W+D)\sim A+E$ for some integer $m>0$, ample $A$ and effective $E$. Off $E$ one has $h_{K_W+D}\ge m^{-1}h_A-O(1)$. Apply the inequality above with $\epsilon=1/(2m)$. Also $h(P)\ll h_A(\widetilde P)+1$ for a lift $\widetilde P\in W(k)$, because $bA-\rho^*\mathcal O(1)$ is ample when $b$ is large. For all points off the finitely many lower-dimensional excluded loci, including the locus without a unique lift, this yields
$$
 h(P)\ll N_D^{(1)}(\widetilde P)+1.
$$
For good primes, a contact of $\widetilde P$ with $D$ implies its image reduces to the projective coordinate boundary: extend $\rho$ and the boundary containment over the integers outside a finite set. If $P=[t_i^e]$, such a reduction implies that some $v_\mathfrak{p}(t_i/t_{i_0})\ne0$, because exponentiation multiplies all valuations by $e$ and projective coordinate rescaling shifts them equally. Consequently
$$
 N_D^{(1)}(\widetilde P)
 \le 2\sum_{i\ne i_0} h(t_i/t_{i_0})+O(1)
 \le 2(|I|-1)h([t_i])+O(1).
$$
The first inequality sums the finite-place weights once per support prime and bounds this by the sum of absolute valuations, which is at most $h(r)+h(1/r)=2h(r)$ for a ratio $r$. The second is the coordinate-projection height bound. Since $h(P)=e h([t_i])$, there are constants $C,C'$ independent of $e$ with
$$
 (e-C)h([t_i])\le C'.
$$

We can assume this bound on all of $U(k)$ by a finite descent on dimension, allowing the constants to increase. Recurse on the intersections with $U$ of the images of $E$, the Vojta exceptional locus, and the complement of an isomorphism locus; each closure has dimension less than $\dim V$. Start with the finitely many irreducible components over $k$. If one is irreducible but not geometrically integral, its $k$-points lie in the union of the pairwise intersections of its distinct geometric components (Galois permutes these transitively); this union is defined over $k$ and has lower dimension. Zero-dimensional strata have only finitely many possible $P$, so $h([t_i])=h(P)/e$ proves the corresponding bound. The recursion uses only varieties, not degrees $e$. Finally, Northcott over the fixed field gives a strictly positive lower bound for positive heights in $\mathbb P^{|I|-1}(k)$ (consider the finite set below height 1), so all the applicable projective points $[t_i]$ have height zero for sufficiently large $e$. Kronecker's theorem puts every ratio in $\mu(k)$, as desired. $\square$

**Corollary 2.** Let $d=[k:\mathbb Q]$, $M=2^{d+2}$ and $w_i=M^i$, for $1\le i\le r$. For sufficiently large $e$ coprime to $\lvert\mu(k)\rvert$, every solution of
$$
 \sum_{i=1}^r w_i(a_i^e-b_i^e)=0,\qquad (a_i,b_i)\in k^2
$$
satisfies $a_i=b_i$ for every $i$.

**Proof.** Partition the nonzero terms into minimal zero subsums. On each subsum divide the coordinates by one nonzero coordinate; these normalized values lie in $\mu(k)$, and omitted terms are represented by zero. Every nonzero difference of two such normalized $e$-th powers has absolute value at least $2^{1-d}$ in a chosen complex embedding, since it is a nonzero algebraic integer and its other conjugates have absolute value at most 2. All differences have absolute value at most 2. If $i$ is the largest index with a nonzero difference, then $2^{1-d}M^i>2\sum_{j<i}M^j$, a contradiction to the sum being zero. Thus each pair vanishes separately and, by the coprimality, its two terms have equal coordinates. This holds in each subsum and for omitted zero pairs as well. $\square$

## 2. A smooth hypersurface through the prescribed variety

**Lemma 3.** With $X$ as in the theorem, write $\mathcal I_X$ for its ideal sheaf in projective space. Take homogeneous forms $g_i$ of some common degree $D\ge1$ generating $\mathcal I_X$ after the usual local trivializations, each generator repeated $R=N+1$ times. This is achievable by taking a homogeneous generating set and multiplying each by all monomials of complementary degree. For every integer $e\ge3$, one can effectively find independent choices of forms $B_i$ of degree $D$ over $k$ such that the ordinary projective hypersurface
$$
 F_{e,\mathbf B}=\sum_i w_i((B_i+g_i)^e-B_i^e)=0
$$
is smooth and geometrically integral.

**Proof.** Let $\mathcal B$ be the affine parameter space of all tuples $\mathbf B$. Work geometrically for dimension and smoothness. Evaluation at any fixed projective point is surjective for each form $B_i$ and independent across indices. At $x\in X$, the projective spatial derivative in a local trivialization is $e\sum_i w_i B_i(x)^{e-1}\,dg_i(x)$. The $dg_i(x)$ span a space of dimension $c=\operatorname{codim}X$ since $X$ is smooth of that codimension. The coordinatewise power map $b_i\mapsto w_i b_i^{e-1}$ is finite and surjective, so vanishing of this derivative imposes codimension $c$ on $\mathcal B$ at fixed $x$. The incidence over $X$ has dimension at most $\dim\mathcal B+\dim X-c<\dim\mathcal B$; its projected closure is proper.

At $x\notin X$, the first jets $(b_i,dB_i(x))$, with $b_i=B_i(x)$, are arbitrary and independent, since $D\ge1$. In one affine chart write $\alpha_i=(b_i+g_i(x))^{e-1}-b_i^{e-1}$. If all $\alpha_i$ vanish, choose a generator with $g(x)\ne0$; its $R$ copies impose $R$ independent finite-choice conditions on the $b_i$, because each difference polynomial is nonzero in characteristic zero. Otherwise the equation $F(x)=0$ is one independent condition on the values (its corresponding derivative in $b_i$ is $e w_i\alpha_i\ne0$). At fixed such values the $N$ spatial derivatives of $F$ depend on $dB_i(x)$ with nonzero scalar coefficient $e w_i\alpha_i$; vanishing therefore imposes $N$ independent affine linear conditions. In either case the bad parameter fiber has codimension at least $N+1$. Including the variation of $x$ gives dimension at most $\dim\mathcal B-1$, so the projected closure is proper.

This proves there is a nonempty parameter open giving smooth hypersurfaces. The underlying finite-dimensional affine space has dense $k$-points since $k$ is infinite. Enumerate $k$-rational coefficients, test that the form is nonzero and that its projective Jacobian singular locus is empty by homogeneous saturation or equivalent Gröbner-basis computations. This terminates. A nonzero smooth hypersurface in $\mathbb P^N$ for $N\ge2$ is geometrically integral: repeated factors or the intersection of two distinct positive-degree factors would furnish a geometric singular point. $\square$

## 3. The equivalence and effectivity

Let $e_j=j!+1$ for $j\ge2$, and let $Y_j$ be the first smooth hypersurface found by Lemma 3. For all $j$, $X\subset Y_j$. For sufficiently large $j$, $e_j$ is coprime to $\lvert\mu(k)\rvert$, and the exponent is large enough for Corollary 2 with our fixed weights, which depend on the number of repeated generators and $k$ only. For $x\in Y_j(k)$, evaluate the sections in one $k$-linear trivialization at $x$. Corollary 2 gives $B_i(x)+g_i(x)=B_i(x)$ for all $i$, so $x\in X(k)$. This remains true if every evaluated coordinate is zero. The reverse inclusion always holds.

Given the smooth hypersurface oracle and $X$, interleave enumeration of $X(k)$ with queries on $Y_j$. At round $j$, inspect the next finite stage of a fixed projective-coordinates enumeration and then issue the oracle query. Stop with “yes” if the enumeration finds a point, with “no” if any oracle answer is “no”. Each query terminates by the hypothesis of the reduction. A negative answer never occurs on a positive instance, and eventual equality guarantees a negative answer on a negative instance. This is a uniform terminating oracle reduction without computing when equality starts. By Poonen's [Theorem 1.1(i)](https://ems.press/content/serial-article-files/31670?nt=1), the same oracle consequently decides rational-point existence on arbitrary $k$-varieties. The reverse implication is immediate. As in Poonen's Theorem 1.1(ii), finding one point by enumeration when the oracle says “yes” and removing it iteratively also lists the exact finite point set on inputs promised finite. There is no claim of a single oracle query or of a concrete exponent threshold.

## Relation to neighboring results

- [David Ganz, *Stable maps of every degree and entire curves on a smooth hypersurface*, 14 December 2026, Theorem 14.1](https://hexagonmath.org/pdf/2612.01836v1#page=82) gives a stronger point-preserving construction for families under a truncated Vojta hypothesis. For fixed input, his estimates (14.4)–(14.5) also give a computable sequence with eventual equality: choose his auxiliary parameter to be an unramified rational prime of sufficiently rapidly increasing height, avoiding the computable discriminant locus. This yields the same oracle equivalence. The proof here instead uses paired high powers and a direct incidence argument for smoothness.

- The result is Poonen's §12(iii), not the bounded-dimension §12(i). The latter is a different statement and does not supply the required diagonal rigidity.
- For earlier arithmetic encodings, see [Cornelissen (1999), Remark 10](https://doi.org/10.1016/S0764-4442(99)80002-0) and [Poonen (2010), Remarks 1.4 and 1.7](https://arxiv.org/abs/0902.3961) on polynomial injections. The construction here uses paired powers of arbitrary fixed arity and also makes the containing hypersurface smooth.
- Taking a norm of the defining equations does compress the rational vanishing conditions into one polynomial, but this compression is singular at all desired points when the norm degree is greater than one. The difference of powers in Lemma 3 is what supplies independent first derivatives along $X$.
- Poonen's [*Automorphisms mapping a point into a subvariety*, Lemmas 4.1–4.2](https://arxiv.org/pdf/0902.3571#page=3) treats integer points on smooth affine hypersurfaces; its smooth projective re-embedding need not remain a hypersurface. [Ganz, 2026, §26](https://hexagonmath.org/pdf/2612.00619v1#page=92) encodes existence of rational *lines* on a smooth hypersurface and can supply a rational point regardless of the input. [Davidson and Wooley, 2026](https://hexagonmath.org/2612.01182v1) use weak Bombieri–Lang to bound solution counts at fixed degree, not to exclude all nontrivial rational points of the paired-weight equations for large exponents. These are scope distinctions, not priority claims.
- The proof uses the pinned theorem as a mathematical input. For the source's independent verification and scope see the [MIT verification page](https://math.mit.edu/~drew/vojta/). No algorithm for rational points without the hypersurface oracle, and no Hilbert-tenth undecidability result over $k$, is asserted here.

