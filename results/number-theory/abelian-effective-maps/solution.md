# Computing maps to abelian varieties with prescribed contacts over number fields

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

We give an algorithm to find all nonconstant near-maps from a normal variety to a simple abelian variety over a number field, subject to prescribed orders of contact with a reduced ample divisor. Simplicity is required only over the ground field. This gives an effective number-field version of a finiteness theorem of Bartsch. For arbitrary abelian varieties we compute all pointed maps from a given smooth curve when the specified image point lies outside the exceptional set. We derive the degree bound by sampling whole fibers of a map to the projective line, summing their logarithmic discriminants, and applying OpenAI's effective truncated Vojta theorem. A trace argument computes the translations even when the source has no rational point.

## 1. Two enumeration problems

Let $K$ be a number field and $A\hookrightarrow\mathbf P^N$ an abelian variety of positive dimension $a$, with hyperplane bundle $H$. Let $D_i$ be nonzero effective Cartier divisors defined over $K$ such that $D=\sum_{i=1}^lD_i$ is reduced and ample. Put $U=A\setminus D$. Let $M\subset\mathbf N^l$ be a decidable additive monoid containing zero but no coordinate vector. The order condition is that the vector of orders of the $D_i$ at every geometric prime of the source belongs to $M$. A map must also have image meeting $U$. The strong Campana condition allows in coordinate $i$ zero or any order at least $m_i\ge2$, allowing only zero at infinite weight.

**Theorem A (unpointed).** Assume $A$ is simple over $K$, not necessarily geometrically simple. For every normal geometrically integral $K$-variety $V$, one can compute the complete finite set of nonconstant rational maps $V\dashrightarrow A$ over $K$ satisfying the order condition. These are near-maps: they are defined on an open set with complement of codimension at least two and satisfy the condition there. Properness of $A$ gives this domain in any case.

**Theorem B (pointed).** Drop the simplicity hypothesis. Let $Z$ be the closure of the union of admissible translates of positive-dimensional abelian subvarieties. This locus is computable by [1]. Given a smooth geometrically integral curve $C/K$, possibly open, $c\in C(K)$ and $x\in U(K)\setminus Z$, one can compute all complex algebraic maps $C_{\mathbf C}\to A_{\mathbf C}$ satisfying the order condition and $f(c)=x$. They are finite in number, and defined over a common finite extension of explicitly bounded degree. A supplied finite extension containing the data may equivalently be used as the ground field.

Bartsch [2, Theorems A and C] proved finiteness for geometrically simple targets with simple normal crossings Campana boundary in the unpointed arithmetic setting over fields finitely generated over $\mathbf Q$, and proved a geometric Hom-scheme theorem. His published Theorem A uses simplicity over $\overline K$. Theorem A here gives an algorithm over number fields and allows $K$-simplicity, singular boundary and more general contacts. For unrestricted products, even ample boundary does not suffice for unpointed finiteness [2, Remark 1.2].

The arithmetic input is the effective truncated Vojta theorem [3], as used in [1]. All algorithms are terminating searches, with no practical complexity claim.

## 2. A height estimate with a fixed slope

Write $\partial(E)=\log|\mathrm{Disc}\,E|/[E:\mathbf Q]$. Fix a model and an initial finite set of places $S$ containing the archimedean places. Fix a positive integer $r$. We need two versions of the following estimate:
$$
 h_H(P)\le B_r\partial(E)+O_{S'}(1),\qquad [E:K]\le r. \tag{1}
$$
Here $P\in U(E)$ satisfies the arithmetic order condition outside places above $S'\supset S$. The slope is a computable positive integer **independent of the enlargement $S'$**. The implicit constant is independent of $E$ and $P$.

For Theorem B the estimate holds for all such $P\notin Z$. In fact, form the full finite tree of Sections 5–6 of [1] just once for $r,S$. At each positive-dimensional node, in its auxiliary field, the resolved model has separated strict transforms $R',G'$, reduced exceptional divisor $E_{\rm exc}$, effective $K_Y\ge E_{\rm exc}$ and big $L=K_Y+R'$. Here $R$ collects disallowed geometric prime components of the pullback and $G$ the remaining components. Write $H$ for the pullback as well; $mL-H$ is big for an effectively chosen integer $m>0$. On the isomorphism open excluding the finitely many proper loci in that node, with the exact heights of [1], the old estimate (4a) is replaced by
$$
 2N^{(1)}(R',y)\le h_{R'}(y)+h_{E_{\rm exc}}(y)+2b(S')
 \le h_L(y)+2b(S'),\qquad
 b(S')=\sum_{p\text{ rational below }S'_{\rm fin}}\log p .
$$
Indeed all extra places over each rational prime contribute at most $\log p$ to the normalized truncated count, by the local degree formula. At other retained places a simple contact outside $E_{\rm exc}$ would be disallowed. The fixed instance of [3] on $Y$ has error $(mh_L-h_H)/(2m)+C_0$. As in [1], on replacing the minimal field by the compositum with $E$, the lost truncated mass is covered by the relative different, and adjoining the auxiliary field adds a bounded amount to $\partial(E)$. Substitution gives
$$
 h_H(P)\le2m\{\partial(E)+c+b(S')\}.
$$
No exceptional locus or choice of $m$ changes with $S'$. Take the maximum of $2m$ over the finite tree, including 1 in the maximum. Zero-dimensional leaves cost constants only.

For Theorem A we require (1) for the points of a nonconstant $K$-curve map, apart from finitely many points of its source. Begin at $A$ with the same top step: $R=D$ is ample and $K_A$ is trivial. Replace the proper excluded locus by the union of its finitely many conjugates over $K$. If the curve image is not contained in this union, only finitely many source points are lost. Otherwise its geometrically integral $K$-closure is contained in a geometric component and hence in the intersection of all conjugates of that component. Decompose and repeat until arriving at a proper geometrically integral $K$-subvariety $X$ containing the image: distinct conjugates give a strict dimension drop. Use all such components in the finite tree, without knowing the map.

Every such positive-dimensional proper $X\subset A$ has finite geometric stabilizer: the connected stabilizer descends to $K$, hence is zero by $K$-simplicity. Thus $X$ is of general type [4, Theorem 3]. On a smooth projective resolution take the empty boundary in [3], with $mK_Y-H$ big and tolerance $1/(2m)$. Choose an effective representative of a positive multiple of $K_Y$, and a nonnegative height for that multiple off its support, as in [1]. Equivalently use the usual lower bound for $h_{K_Y}$ off that support. Rearranging gives (1) with slope $2m$ on a dense open, **without any order condition** on these proper strata. All omitted images and supports are taken with their conjugates, and the dimension drops again. A resolution over $K$ can be used; alternatively adjoin its fixed field of definition as in [1]. Compute the maximum slope before choosing the curve.

This latter recursion also computes $W(K)$ for every proper closed $W\subset A$ defined over $K$ in Theorem A: set $E=K$, use the effective constants and enumerate points of bounded height, and handle the smaller-dimensional closed sets recursively. No generators of $A(K)$ are needed.

## 3. Sampling a complete fiber of a curve

Let $\bar C/F$ be a smooth projective geometrically integral curve of genus $g$ over a number field $F\supset K$. Remove a nonempty finite Galois-stable set $T$ of $s$ geometric points containing all the original punctures. Take
$$
 d=s\max(1,\lceil 2g/s\rceil).
$$
By Riemann–Roch the divisor $(d/s)\sum_{P\in T}P$ is basepoint-free. Avoiding finitely many proper linear conditions over an infinite field gives a function $u:\bar C\to\mathbf P^1$ having exactly this polar divisor, of degree $d$.

Let $f:\bar C\to A$ be defined over $F$, admissible off $T$. Assume (1) applies away from finitely many source points and that $[F:K]d\le r$. For positive integers $t\to\infty$ away from the branch values and these finitely many images, write the fiber as $\coprod_j\operatorname{Spec} E_j$ with points $P_j$ and $d_j=[E_j:F]$, $\sum_jd_j=d$.

**Integrality.** Spread out the smooth proper curve, the maps $u,f$, the pole divisor and the decompositions of the $f^*D_i$ over the integers of $F$ with finitely many primes removed. The pullbacks extend with exactly the given horizontal multiplicities after discarding the finitely many vertical components and failure loci. The closures of the poles remain over infinity. One may separately mark closed points without splitting their residue fields; conjugate geometric primes have the same vector. Include in $S_f$ the projections of the removed places to $K$, together with $S$. At places away from $S_f$ the integral value $t$ excludes reduction to a pole, and each marked order vector at $P_j$ is a sum of allowed vectors with nonnegative coefficients, the local intersection orders with the closures. Thus it belongs to $M$. The same $S_f$ works for the **entire sequence of fibers**.

**Discriminants.** Write $B=\Gamma(u^{-1}\mathbf A^1,\mathcal O)$, a finite torsion-free and hence free $F[T_0]$-module of rank $d$, with $T_0=u$. Take a basis and multiply its members by a fixed nonzero integer large enough to make them integral over $\mathcal O_F[T_0]$ (clear denominators in their monic equations). The determinant $\Delta(T_0)$ of their trace pairing is a nonzero polynomial in $\mathcal O_F[T_0]$, and
$$
 \deg\Delta=2g-2+d+s=:\ell .
$$
Indeed over an algebraic closure the completed local factors at a finite value are $T_0-t_0=z^e$ after a change of uniformizer in characteristic zero. The basis $1,z,\ldots,z^{e-1}$ has discriminant of order $e-1$. The determinant changes by a unit under local basis change. Sum these orders by Riemann–Hurwitz, subtracting $d-s$ for the poles [5].

Specialization commutes with trace. The specialized basis spans a full integral lattice inside $\prod_j\mathcal O_{E_j}$, so $\prod_j\mathfrak d_{E_j/F}$ divides $(\Delta(t))$, with $\mathfrak d$ the relative discriminant ideal. This follows by taking determinants locally over each discrete valuation ring. Consequently
$$
 \sum_j d_j\partial(E_j)
 \le d\,\partial(F)+\frac{\log|N_{F/\mathbf Q}\Delta(t)|}{[F:\mathbf Q]}
 \le \ell\log t+O_F(1). \tag{2}
$$
The constant also depends on the fixed curve and basis. This uses the full normal affine module, not a power basis that may contribute further zeros. No irreducibility assumption on the fiber is required.

**Degree.** Put $b=\deg f^*H$. For any rational $q<b/d$ the divisor $f^*H-q u^*\mathcal O(1)$ has positive degree, so a positive multiple is ample and its height is bounded below. The reverse comparison holds for $q>b/d$. Thus uniformly over the fiber,
$$
 h_H(f(P_j))=\frac bd\log t+o(\log t).
$$
This sandwich uses no assertion that a degree-zero height is bounded. Multiply (1) for each $j$ by $d_j$, sum using (2), divide by $\log t$ and pass to the limit. We obtain the effective bound
$$
 b\le B_r(2g-2+d+s). \tag{3}
$$
The unknown constants for the particular map disappear.

## 4. A bounded family of maps

For Theorem A take any dense smooth affine open $V^0\subset V$ of positive dimension, with a smooth projective compactification $X$ over $K$ having a divisorial boundary. Such a model is computable by resolution in characteristic zero. Zero-dimensional sources need no treatment. Fix a very ample bundle $J$ embedding $X$ and write $p=\dim X$. Each rational map in question extends to a morphism $f:X\to A$ by [6, Theorem 3.1].

Intersect with $p-1$ general hyperplanes over $K$ to get a smooth geometrically integral curve $\bar C$ (use $X$ if $p=1$). For a fixed nonconstant $f$ the choice can be made to avoid the codimension-two intersections and singularities of the boundary and the supports of all pullbacks in $V^0$, and to meet their components transversely. The restriction is nonconstant since $J^{p-1}\cdot f^*H>0$. Its contacts in $V^0$ are allowed. Mark the boundary points and an additional general hyperplane section as $T$. The genus and the number $s$ of marked points depend only on this fixed model and embedding, not on $f$. In particular $s>0$. Apply Section 3 with $F=K,\ r=d$ and the second form of (1); the curve and map on it are over $K$. This bounds
$$
 J^{p-1}\cdot f^*H\le B_d(2g-2+d+s).
$$

For Theorem B every map extended by properness to $\bar C$ is defined over a common extension $F/K$ of bounded degree. If $g=0$ all maps are constant. Otherwise the map minus $x$ factors via the Abel–Jacobi map based at $c$ and a homomorphism from $\mathrm{Jac}(\bar C)$ to $A$ [7, Proposition 6.1]. Each such homomorphism is defined over $\overline K$: the graph is an abelian subvariety whose torsion points are algebraic and Zariski dense, so its homogeneous ideal descends. The group of homomorphisms embeds in the integer lattice of maps of period lattices and hence is free of finite rank $h\le4ga$. Its Galois image is finite because a basis is defined over a common finite extension. A finite subgroup of $\mathrm{GL}_h(\mathbf Z)$ injects modulo 3: a prime-order element $I+3^jB$ of the kernel with $j\ge1$ maximal is impossible since the entries of its prime-th power minus $I$ have minimum 3-adic valuation $j$ for prime order different from 3 and $j+1$ for order 3, by expansion. The field cutting out this action therefore satisfies $[F:K]\le3^{(4ga)^2}$.

Take $T$ to be the punctures, or $\{c\}$ if there are none. The preimages of $D$ and $Z$ are finite since $f(c)=x\notin D\cup Z$. Thus (3) with the first form of (1) and $r=d\,3^{(4ga)^2}$ bounds the degree. Use $X=\bar C$ and any projective embedding $J$.

For both theorems let $b_0$ be the resulting integral bound. We describe effective parameterization to avoid assuming an oracle for the scheme of maps. Choose $n\ge b_0$ large enough that degree-$n$ ambient forms span $H^0(X,nJ)$, possible by Serre vanishing and computable by linear algebra and the Hilbert polynomial in sufficiently large degrees. One can also test surjectivity directly by computing global sections. For any map with this bound the bundle $nJ-f^*H$ is generated by global sections. Indeed, to find a section nonvanishing at $z\in X$, take a hyperplane pullback $L\in|f^*H|$ avoiding $z$. Project $X$ by general linear projection finitely to $\mathbf P^p$ so that the image of $z$ avoids that of $L$: the center can miss the union of the lines from $z$ to the support of $L$, which has dimension at most $p$. Use the identity if the ambient dimension is $p$. The pushed-forward divisor is cut out by an equation of degree $J^{p-1}\cdot L$ whose pullback vanishes on $L$ with at least its multiplicities and not at $z$. Multiply by a suitable power of a linear form avoiding $z$, and divide by the defining section of $L$. This gives the required section. Constant maps cause no problem.

Multiplying the coordinate sections of $f$ by generators gives a collection of degree-$n$ tuples defining the map on opens covering $X$. At most $h^0(X,nJ)$ tuples are needed, since multiplication by any nonzero coordinate section injects the generator space into $H^0(X,nJ)$. Conversely cover, projective compatibility, the equations of $A$, nonconstancy and any pointed condition are tests in algebraically closed fields. We need not impose the degree bound itself on this parameter space, since a harmless larger bounded family suffices.

The order condition on $V^0$ or $C$ is likewise constructible. At a point of this smooth open compute local orders in powers of the maximal ideal. They are nonnegative integral combinations of the geometric prime vectors by local factorization; conversely a general smooth point of each prime away from the others sees its own vector. Thus it suffices to test every point. Use finitely many homogeneous generators of the marked ideal sheaves on $A$ and take the minimum order of their substitutions in a tuple nonzero at that point. This gives the desired order because the ideals are Cartier. A generator of degree $e$ gives either a section identically zero or local order at most $enJ^p$, by restriction to a general complete intersection curve through the point. The image must meet $U$, so not all generators of a marked ideal vanish identically. Only finite jet tests and finitely many membership queries to $M$ are required.

All maps in this bounded parameter space form **finitely many classes modulo translations of $A$**. Over $\mathbf C$ two maps inducing the same homomorphism on integral first homology differ by a constant: the difference lifts to the universal vector cover of $A$ and the source is compact and connected. Thus there are at most countably many classes. Each class is constructible, since being a translate is a first-order test. A countable constructible cover of a complex algebraic set has a finite subcover: on each irreducible component some member contains a dense open, since countably many proper closed sets cannot cover it, and one continues by dimension. The same holds for constructible sets. Algebraic representatives can be found by search and quantifier elimination: pick an algebraic tuple in the nonempty set not yet covered, then remove its entire class. Algebraically closed field transfer ensures an algebraic tuple when there is a complex one. For Theorem B the translation is fixed by $f(c)=x$, completing its algorithm; include the constant map when appropriate.

## 5. Computing the translations without a rational base point

In Theorem A choose a closed point of $V^0$ of degree $e$ over $K$, with conjugates $c_1,\ldots,c_e$. Normalize each nonconstant representative by $g(c_1)=0$. Valid translates are among $f=g+y$ with $y\in A(\overline K)$; the admissible shifts on $V^0$ form a computable constructible set $W_g$ by the preceding argument, or by imposing the algebraic group law on charts.

Its closure is proper. Choose a point $z$ of $V^0$ and a tangent vector on which $dg$ has nonzero value $v$, viewed as an invariant vector on $A$. If this vector were tangent to every component of $D$ at every general smooth point, its local analytic flow would preserve each component, putting it in the Lie algebra of the stabilizer of $D$, impossible by ampleness. Thus there is a point $w$ on just one smooth marked component where $v$ is transverse. At shift $y=w-g(z)$ the pullback has a forbidden coordinate order vector at $z$. The same is true on a nonempty open of shifts: the incidence $(z',y')$ with $g(z')+y'$ in that smooth component and transverse in the $z'$ direction projects smoothly to the shift parameter there. This proves the assertion.

For a $K$-defined map in this class the point
$$
 Q=\sum_{j=1}^e f(c_j)=[e]y+\sum_{j=1}^eg(c_j)
$$
belongs to $A(K)$. The displayed morphism in $y$ is finite, so the image of $\overline W_g$ is a proper closed set. Its finite union of conjugates is proper and defined over $K$. Section 2 computes all its $K$-points. Solve the finite fibers above them, retain the admissible maps, and test descent by comparing the maps under a finite Galois group containing all coefficients.

Finally check the original order condition on $V$, not only on $V^0$. On any affine patch let $h=(h_0:\dots:h_N)$ be rational coordinates of the map, and let $G_{ij}$ be homogeneous ideal generators for $D_i$ on $A$. At a geometric prime of that patch, normality gives a discrete valuation $v$. The $i$-th order is
$$
 \min_j\{v(G_{ij}(h))-\deg(G_{ij})\min_b v(h_b)\}.
$$
Ignore identically zero entries in minima. Indeed, after normalizing the coordinates by a common local scalar so that their minimum valuation is zero, every $G_{ij}$ has nonnegative valuation on these coordinates and the minimum gives the order of the pulled-back ideal. Take an affine cover of all of $V$, including $V\setminus V^0$. Check the finitely many primes appearing in the zero and pole divisors of the nonzero functions on each patch. At every other prime the vector is zero. There are no extra conditions in codimension at least two. This verifies precisely the near-map condition and finishes Theorem A.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. A. Kravatskiy, [Effective exceptional sets for contact conditions on abelian varieties](https://opensmallproblems.github.io/notes/abelian-contact-exceptional/), OpenSmallProblems, Sections 5–6 and Corollary 5.
2. F. Bartsch, [On the finiteness of maps into simple abelian varieties satisfying certain tangency conditions](https://doi.org/10.1112/blms.70119), Bull. London Math. Soc. **57** (2025), no. 9, 2723–2730; [preprint](https://arxiv.org/abs/2502.09414).
3. OpenAI, [Vojta's conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
4. D. Abramovich, [Subvarieties of semiabelian varieties](https://www.numdam.org/item/CM_1994__90_1_37_0.pdf#page=3), Compositio Math. 90 (1994), Theorem 3.
5. Stacks Project, [Trace discriminants](https://stacks.math.columbia.edu/tag/0BVH) and [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B).
6. J. S. Milne, [Abelian varieties](https://www.jmilne.org/math/xnotes/AVs.pdf#page=4), Theorem 3.1.
7. J. S. Milne, [Jacobian varieties](https://www.jmilne.org/math/xnotes/JVs.pdf#page=19), Proposition 6.1.
