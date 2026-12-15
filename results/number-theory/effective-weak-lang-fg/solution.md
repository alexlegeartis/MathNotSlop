# Effective weak Bombieri–Lang over finitely generated fields

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

For a fixed presented finitely generated field of characteristic zero and a positive-dimensional projective variety of general type, we compute a proper closed subset containing all its rational points. We can also list the points off a supplied closed set if every positive-dimensional geometrically integral subvariety over the ground field meeting the complement is of general type. The first step bounds degrees of rational sections by averaging the discriminants of complete fibers on curves. The second specializes dominant families of bounded sections. The only arithmetic input is OpenAI's effective truncated Vojta theorem over number fields. We apply the construction to compute the maps in Bartsch's finiteness theorem, allowing simplicity over the ground field and more general contacts.

## 1. The two algorithms

Let $K=k(B)$ with $k$ a number field and $B/k$ a smooth projective geometrically integral variety. This is our presentation of the field. Every field finitely generated over $\mathbf Q$ has such a presentation by taking its relative algebraic constants and resolving a projective model. A projective variety is of general type if its smooth projective resolution has big canonical bundle.

**Theorem 1.** Let $X$ be a geometrically integral positive-dimensional projective variety of general type over $K$.

1. One can compute a proper closed $K$-subset $D_K\subsetneq X$ containing $X(K)$.
2. Suppose a proper closed $Z\subset X$ is supplied with the promise that every positive-dimensional geometrically integral closed $K$-subvariety meeting $X\setminus Z$ is of general type. One can compute the complete finite set $X(K)\setminus Z$.

The closed set in part 1 may depend on the field. We do **not** compute the geometric exceptional set $E(X,\varnothing)$ of OpenAI [2, Theorem C]. If its equations are supplied, part 2 applies. The assumption in part 2 is a promise and need not be decidable by this algorithm.

Specialization and the transfer of Lang's conjectures are not new. Bresciani [6, Theorems A–C] proves in particular that geometric Lang and weak Lang over $\mathbf Q$ imply strong Lang over finitely generated fields. OpenAI [8] proves strong Bombieri–Lang on the geometric open, using a vertical adjustment and a specialization argument. That paper distinguishes its finiteness assertion from effective finiteness or computing the geometric locus. Here we use its effective **number-field** Theorem A [2]. We construct a bounded parameter space by averaging complete fibers, then use a dominant specialization separately on each parameter stratum.

For the application let $A/K$ be a positive-dimensional abelian variety and $D_i$ nonzero effective Cartier divisors over $K$ with $D=\sum_{i=1}^l D_i$ reduced and ample. Let $M\subset\mathbf N^l$ be a decidable additive monoid containing zero but no coordinate vector. Call a rational map $f:V\dashrightarrow A$ from a normal geometrically integral $K$-variety admissible if its image meets $A\setminus D$ and its order vector $(\operatorname{ord}_W f^*D_i)_i$ belongs to $M$ at each geometric prime divisor $W$ of $V$. This is a near-map condition: by properness, the map is defined off a subset of codimension at least two.

**Theorem 2.** If $A$ is simple over $K$, one can compute all nonconstant admissible maps over $K$. There are finitely many. One can also compute $W(K)$ for every proper closed $K$-subvariety $W\subsetneq A$.

Bartsch [1, Theorem A] proves finiteness for geometrically simple targets with simple normal crossings Campana boundary over finitely generated fields of characteristic zero. The corresponding $M$ permits each coordinate to be zero or at least its prescribed weight, permitting only zero at infinite weight. Theorem 2 gives an algorithm and does not require geometric simplicity. Its last assertion requires no Mordell–Weil generators. Goel [7, Theorem 1] treats a different input, a subgroup given by explicit generators.

## 2. A relative height inequality

Embed $X$ in $\mathbf P^N_K$. For $b=\dim B>0$ fix a very ample $J$ on $B$. Let $\mathcal X$ be the closure in $B\times\mathbf P^N_k$, and take a smooth projective resolution $\mu:Y\to\mathcal X$ over $k$. The generic fiber of $\pi:Y\to B$ is a smooth projective resolution of $X$, by generic smoothness. Write $Q=\pi^*J$ and $H$ for the pullback from the second factor. Use the projective heights of these two factors. For a number field $F$ put
$$
 \partial(F)=\frac{\log|\operatorname{Disc} F|}{[F:\mathbf Q]}.
$$

**Lemma 3.** Given $r\ge1$ one can compute a proper closed $k$-subset of $\mathcal X$ and integers $m>0$, $a\ge0$ such that off this subset
$$
 h_H(P)\le m\,\partial(F)+a h_J(u)+O(1),\qquad
 P\in\mathcal X(F),\quad u=\operatorname{pr}_B P,\quad [F:k]\le r. \tag{1}
$$
Here $h_H(P)$ means the height of the second coordinate.

*Proof.* Choose $m,a$ so that $mK_Y+aQ-H$ is big. Indeed on the generic fiber $K_Y$ restricts to its canonical class and is big. After subtracting a fixed very ample $J_Y$ as well, $mK_Y-H-J_Y$ has a nonzero generic section for some $m$. Its vertical poles have proper closed images on $B$ by properness. Pulling back a section of a sufficiently large multiple $aJ$ vanishing to high order on these images clears the poles. The required sections can be found by search.

Apply [2, Theorem A] on $Y$ with empty boundary, this big bundle, tolerance $1/m$ and degree bound $r$. Present $K_Y$ as a difference of globally generated bundles with generating sections. Tensor products and the Segre embedding give the exact presentation $mh_{K_Y}+a h_Q-h_H$ for the big bundle. Thus $h_{K_Y}$ cancels. Replacing the minimal field of a point by $F$ can only increase the logarithmic root discriminant. Omit the nonisomorphism locus and the image of the exceptional set; the latter is closed by properness and proper by dimension. This proves (1). $\square$

The same argument over a number field, without $B$ or $Q$, gives a computable projective height bound outside a computable proper closed set for rational points on any positive-dimensional projective variety of general type. Enumerate the remaining bounded-height points and append them to that closed set. The enlarged set is still proper. This proves part 1 of Theorem 1 for number fields. We henceforth take $b>0$.

## 3. Sampling all points of a fiber

We recall the calculation of [3, Section 3]. Let $C/F_0$ be a smooth projective geometrically integral curve of genus $g$ over a number field. Mark a nonempty Galois-stable set of $s$ geometric points. Set
$$
 d=s\max(1,\lceil 2g/s\rceil).
$$
Riemann–Roch gives a function $v:C\to\mathbf P^1$ with pole divisor $d/s$ times the sum of the marked points: the linear system is basepoint-free, and we avoid finitely many proper linear conditions. For positive integers $t\to\infty$ away from the branch values write the complete fiber as $\coprod_j\operatorname{Spec} F_j$ with points $P_j$ and $d_j=[F_j:F_0]$, $\sum_jd_j=d$.

The coordinate ring of $v^{-1}\mathbf A^1$ is free of rank $d$ over $F_0[v]$. Multiply a basis by a fixed nonzero integer to make its members integral over $\mathcal O_{F_0}[v]$. The trace determinant $\Delta(v)$ of the resulting basis has degree $2g-2+d+s$: over the algebraic closure the completed local factors at a finite value have parameter equation $v-t_0=z^e$, contributing order $e-1$. Sum by Riemann–Hurwitz, removing the pole contribution $d-s$. The full normal affine algebra matters here, since an arbitrary power basis may give extra zeros.

The specialized basis spans a full lattice in $\prod_j\mathcal O_{F_j}$, so the product of the relative discriminant ideals divides $(\Delta(t))$. Taking norms gives
$$
 \sum_j d_j\partial(F_j)\le d\,\partial(F_0)+
 \frac{\log|N_{F_0/\mathbf Q}\Delta(t)|}{[F_0:\mathbf Q]}
 \le (2g-2+d+s)\log t+O(1). \tag{2}
$$
For a line bundle of degree $e$ on $C$, its height on this fiber is $(e/d)\log t+o(\log t)$, uniformly over the fiber. Compare with every rational multiple of $v^*\mathcal O(1)$ of slope strictly below or above $e/d$, using the lower height bound for positive degree. We need not assume degree-zero heights are bounded.

## 4. Bounded degrees of sections

Let $D_0\subsetneq X$ be the generic fiber of the excluded locus of Lemma 3, with $r$ chosen below. A point of $X(K)\setminus D_0$ gives a rational map $s:B\dashrightarrow\mathbf P^N_k$ whose graph lies in $\mathcal X$. It is defined off a subset of codimension at least two by properness. The pullback of $\mathcal O(1)$ there extends uniquely as a line bundle $L_s$ on the smooth $B$, since Weil divisor classes are unchanged by removing codimension at least two. Its coordinate sections extend by normality. Their common zero locus still has codimension at least two.

Let $\Gamma$ be a smooth geometrically integral general complete intersection of $b-1$ hyperplanes of $J$ over $k$; take $B$ itself if $b=1$. Its genus $g_0$ and the cardinality $s_0=J^b$ of an extra general hyperplane section are fixed. Put $d_0=s_0\max(1,\lceil 2g_0/s_0\rceil)$ and use Lemma 3 with $r=d_0$. Choose $\Gamma$ for the section under consideration, avoiding its indeterminacy and meeting the inverse image of the good open. This is possible by Bertini and the codimension bound. The two degrees on $\Gamma$ are
$$
 e_s=J^{b-1}\cdot L_s,\qquad \deg J|_\Gamma=J^b .
$$
Sample $\Gamma$ as in Section 3 with $F_0=k$, the extra hyperplane points as poles and omitting the finitely many exceptional values. At each point over $t$, the heights in (1) are respectively
$$
 \frac{e_s}{d_0}\log t+o(\log t),\qquad
 \frac{J^b}{d_0}\log t+o(\log t).
$$
Multiply (1) by the residue degrees, sum over the whole fiber, use (2) and divide by $\log t$. Passing to the limit gives
$$
 e_s\le m(2g_0-2+d_0+s_0)+a J^b . \tag{3}
$$
The little-oh terms can depend on the section, but (3) does not. No common open of regularity for all sections is required.

## 5. A parameter space with no redundant representatives

Take an integer $n$ at least the bound in (3) and large enough for degree-$n$ forms to span $H^0(B,nJ)$. Every section in (3) has a representative by a nonzero tuple in $H^0(B,nJ)^{N+1}$. To see this, choose a nonzero coordinate section of $L_s$ with zero divisor $D_s$. Its degree is $e_s$. For a general finite linear projection $B\to\mathbf P^b$, the pushforward of $D_s$ is a hypersurface of degree $e_s$ and its pullback dominates $D_s$ coefficientwise, by the local degree and ramification formulas. Padding by a power of a nonzero linear form gives a nonzero section of $nJ-L_s$. Multiply the coordinate sections by it. The projection and forms can be chosen over $k$ since $k$ is infinite. If $D_s$ is empty the conclusion is immediate. A common zero divisor of the new tuple causes no difficulty for a rational map.

Let $L_0=H^0(B,nJ)^{N+1}$ as a fixed vector space over $k$. For every nonzero tuple $F\in L_0$ representing a rational section define its full linear space of representatives, together with zero, by
$$
 R_F=\{G\in L_0:F_i G_j-F_j G_i=0\text{ in }H^0(B,2nJ)\ \forall i,j\}.
$$
Every nonzero member gives the same rational map. Use the unique reduced row-echelon basis of $R_F$ to parameterize maps over $k$ and its algebraically closed extensions. For each possible rank and pivot pattern require the displayed row space to be the kernel given by its first row $F$. These are finite rank tests. Also require that $F$ give a point of $X\setminus D_0$ at the generic point of $B$, by clearing the fixed denominators in its equations over $k(B)$ and testing identities of sections. To avoid $D_0$ require that at least one of its defining equations give a nonzero section. This gives finitely many constructible sets over $k$ with a universal evaluation
$$
 (t,u)\longmapsto F(t)(u)
$$
defined where the tuple is not all zero. It is defined on a dense open of $B$ for **each** parameter, and distinct geometric parameters give distinct rational maps on $B$. The parameter space may include sections not needed for (3); every $k$-point nevertheless gives a genuine point of $X(K)\setminus D_0$.

## 6. Effective specialization of a parameter stratum

**Lemma 4 (one dominant specialization).** Let $T$ be a geometrically integral $k$-variety. Suppose a rational map $T_K\dashrightarrow Y$ to a positive-dimensional geometrically integral projective $K$-variety of general type is dominant. One can compute a proper closed $k$-subset of $T$ containing $T(k)$.

*Proof.* Replace $Y$ by a smooth projective resolution $Y'$ and compose the rational map with its birational inverse. Dominance is preserved. For a very ample bundle $J'$ find $m>0$ and a nonzero section of $mK_{Y'}-J'$ by enumerating sections. Spread $Y'$, its projective embedding, its canonical bundle and the section over a nonempty open $B^0\subset B$. After shrinking, the projective morphism is smooth of the given dimension with geometrically integral fibers, the canonical line is the relative canonical bundle and the section is nonzero on each fiber. Indeed smoothness, geometric integrality and invertibility of the bundles hold on a dense open by the usual spreading-out theorems. The complement of the zero locus of the section maps to a constructible set containing the generic point, hence containing a dense open. Thus each remaining fiber is of general type with the displayed certificate.

Represent the composite by a morphism on an open of $T\times B^0$. Its image contains a dense open of the total family, by Chevalley's theorem and generic dominance. That dense open meets each fiber after another shrinking of $B^0$, by constructibility on the base. Geometric integrality makes its intersection dense in each such fiber. Therefore every remaining specialization gives a dominant rational map
$$
 e_u:T_{k(u)}\dashrightarrow Y'_u .
$$
In particular one such closed point $u$ can be found effectively. One may enumerate finite extensions of $k$ and points with algebraic coordinates in the presentations, checking smoothness, dimension, geometric integrality, the nonvanishing canonical certificate, a nonempty domain, and dominance by elimination. This avoids any assumption that a good $k$-rational base point exists.

With empty boundary, [2, Theorem A] gives a computable proper closed subset of $Y'_u$ containing $Y'_u(k(u))$: as in Section 2, outside the initial exceptional set and supports of effective auxiliaries there is a computable height bound, so adjoin the finitely many remaining points. The result is proper since the fiber has positive dimension. Its inverse image in the domain of $e_u$, together with the complement of that domain, is closed and proper in $T_{k(u)}$; its complement is a nonempty open by dominance. Every $k$-point of $T$ belongs to this closed set after scalar extension. Pass to a normal closure of $k(u)/k$ and take the finite union of all conjugates, then descend by elimination. Each conjugate remains proper, and $T$ is geometrically integral, so the union is still proper. This proves the lemma. $\square$

## 7. Proof of Theorem 1

For part 1 start the output $D_K$ with the generic exceptional subset $D_0$ from Section 4. On each parameter chart take the projective closure. For components not individually defined over $k$, any $k$-point on one lies in the intersection of its conjugates. Decompose and repeat on these strictly smaller intersections. Discard strata missing the chart, and if its intersection is not dense replace the stratum by the lower-dimensional closure of the intersection. Thus we work on geometrically integral $k$-strata $T$ with a dense open $T^0$ lying in the chart. Handle the smaller-dimensional complement separately.

For $\dim T>0$, compute the closure $Y\subset X$ of the image of $T^0_K\dashrightarrow X$ by evaluation at the generic point of $B$. This is a $K$-defined geometrically integral subvariety. There are two cases.

- If $Y\subsetneq X$, append this **$K$-subvariety of $X$**, not a parameter stratum, to $D_K$. Every parameter in $T^0(k)$ gives a point there: the equations of $Y$ hold identically after substitution of the universal tuple and clearing denominators. The tuple specializes to a nonzero tuple of rational functions on $B$ at each chart parameter.
- If $Y=X$, Lemma 4 computes a proper closed $k$-subset of $T$ containing $T(k)$. Recurse on these lower-dimensional parameter strata.

At dimension zero enumerate the $k$-points and append their actual values in $X(K)$ to $D_K$. The finite union is proper by irreducibility and positive dimension of $X$. Every element of $X(K)$ is covered.

For part 2 apply part 1, decompose $D_K$ into geometrically integral $K$-subvarieties covering its rational points by the same conjugate-intersection procedure, and discard those contained in $Z$. The promise permits part 1 on every remaining positive-dimensional member. Recurse by dimension and check the zero-dimensional answers against $Z$. This proves Theorem 1.

## 8. Prescribed contacts and the proof of Theorem 2

Take $A$ simple over $K$. Every positive-dimensional geometrically integral proper $K$-subvariety has finite geometric stabilizer: the connected stabilizer descends to $K$ and is therefore trivial. Such subvarieties are of general type by Abramovich [4, Theorem 3]. For a proper closed $W\subsetneq A$, decompose and intersect conjugates to cover $W(K)$ as in Section 7. On each positive-dimensional member apply Theorem 1 with empty $Z$. This proves the last assertion of Theorem 2 without imposing any condition on the specialized fibers of $A$.

For the maps, the case of number fields is [3, Theorem A]. Take $b>0$ and apply Section 2 to the closure of $A$ in $B\times\mathbf P^N_k$ with the following modification.

**The top height estimate.** Resolve the horizontal boundary as well. Let $R$ be the reduced sum of the strict transforms of the marked divisors' closures, with simple normal crossings on $Y$. Over a dense base open the chosen model of $A$ is smooth and the resolution there is a sequence of smooth-center blowups, omitting trivial ones. Write $E$ for the reduced sum of the exceptional primes dominating $B$. Shrink the base to discard vertical exceptional primes when discussing contacts. On the generic fiber $Y_\eta$ we have $K_{Y_\eta}\ge E_\eta$ for a suitable canonical divisor by the Jacobian formula and the triviality of the canonical bundle of $A$. Also $K_{Y_\eta}+R_\eta$ is big: a sufficiently large multiple dominates the pullback of the ample $D$, which is $R_\eta$ plus a fixed nonnegative combination of exceptional primes.

Put $L=K_Y+R$. By clearing vertical poles just as in Section 2, choose computable integers $a_0,a_1\ge0$ and $m>0$ with
$$
 K_Y-E+a_0Q\sim F_0\ge0,\qquad mL+a_1Q-H\text{ big}.
$$
Here $F_0$ is a divisor. Use nonnegative heights for $F_0,E,R$ off their supports as in [5, Section 6], so that $h_E+h_R\le h_L+a_0 h_Q$. Use compatible generating-section presentations throughout.

Given $[F:k]\le r$ and a point with unique lift $y\in Y(F)$ on the isomorphism open, suppose that outside a finite set $S'$ of places of $k$ its base point $u$ stays in the good base open and its contact orders against the marked divisors lie in $M$. Include in $S'$ all fixed exclusions of the models. A retained simple contact with $R$ outside $E$ would give a forbidden coordinate vector. Indeed over the good base open away from $E$ the pullbacks of the marked divisors are precisely the labelled strict transforms, and these identities hold on compatible models after fixed exclusions. Thus
$$
 2N_F^{(1)}(R,y)\le h_R(y)+h_E(y)+2\!\!\sum_{p\text{ below }S'_{\rm fin}}\!\!\log p
 \le h_L(y)+a_0 h_Q(y)+O_{S'}(1).
$$
The extra primes contribute at most $\log p$ each to the normalized truncated count by the local degree formula. Apply [2, Theorem A] with boundary $R$, big bundle $mL+a_1Q-H$, tolerance $1/(2m)$ and the fixed model. As in [5], extending the minimal field to $F$ does not decrease the sum of logarithmic root discriminant and truncated count: the ramification loss is covered by the relative different. Hence
$$
 h_L(y)\le\partial(F)+N_F^{(1)}(R,y)
  +\frac{mh_L(y)+a_1h_Q(y)-h_H(y)}{2m}+O(1).
$$
Substitution gives, off a computable proper closed locus,
$$
 h_H(P)\le 2m\partial(F)+(a_1+ma_0)h_J(u)+O_{S'}(1). \tag{4}
$$
The slope and exceptional locus are fixed before $S'$ is enlarged.

**Recursion on the target.** For each fixed $r$, start with (4). On the generic fiber take the proper excluded locus and its geometrically integral $K$-strata, using intersections of conjugate components as in Section 7. This covers every geometrically integral $K$-defined image contained in the locus: it lies in some component and hence in all conjugates of that component. On the positive-dimensional proper strata use (1), with **empty boundary**, by the general-type assertion above. Recurse on their smaller exceptional sets. This gives a finite tree with a computable maximum $M_r$ of the coefficients of $\partial(F)$. For a nonconstant $K$-defined curve map some positive-dimensional node contains the image but does not exclude its generic point.

**Generic degrees.** Pass to a dense smooth affine open $V^0\subset V$ and take a smooth projective compactification $P/K$ with divisorial boundary and a very ample embedding $J_P$. Any rational map to $A$ extends to $P$ [3, Section 4]. For $p=\dim P>0$ cut by $p-1$ general hyperplanes over $K$ to get a smooth geometrically integral curve $C$ of fixed genus $g$. As in [3], the restriction of the given nonconstant $f$ remains nonconstant and admissible outside $s>0$ marked geometric points (the boundary and an extra hyperplane section). It has
$$
 e=\deg (f|_C)^*H=J_P^{p-1}\cdot f^*H .
$$
The hyperplanes may depend on $f$, but $g,s$ do not. Use $d$ of Section 3.

Fix a finite dominant Noether normalization of an affine open of $B$, of degree $d_B$, restricted to where it is finite flat. Points of degree at most $d_B$ over $k$ meet every nonempty open: choose a $k$-point downstairs avoiding the proper closed image of the unwanted closed subset, then any point over it. Use the tree for $r=dd_B$. For the given map spread the curve, marked points and map to the selected node over a dense open of $B$. After shrinking it, fibers are smooth and geometrically integral of genus $g$, the degree $e$ is constant, the marked points spread to a finite étale divisor of degree $s$, and each fiber image meets the node's good open. These facts follow from smoothness, generic flatness and constructibility. At the top node spread the finitely many horizontal marked pullbacks as well: their support points, grouped into closed points, give disjoint finite étale divisors after shrinking, with the same multiplicities. Remove the images of vertical components and failure loci. Thus each such fiber map is admissible outside its marked points.

Pick a closed $u$ in this open with $[k(u):k]\le d_B$. Sample the specialized curve as in Section 3 over $k(u)$. At the top node remove from $k$ the finitely many primes at which $u$ leaves the good base open or at which the models, the map, the pole divisor or the specialized pullback decompositions fail to spread. The integral values of the auxiliary function exclude reduction to a pole. Hence the remaining contacts are sums of allowed vectors with nonnegative integer coefficients, by intersection with the closures of the support points. One enlargement $S'$ works for **every** sampled fiber, though it may depend on $f$ and $u$. On proper nodes no contact condition is used.

Every sample field satisfies $[F:k]\le dd_B$ and $h_J(u)$ is constant as the integer parameter tends to infinity. Sum the chosen node's estimate over the fiber with residue degrees as in Section 4. By (2),
$$
 e\le M_r(2g-2+d+s). \tag{5}
$$
This argument imposes no condition on arbitrary vertical contacts of a varying map on the total space.

**From degrees to maps.** Apply the bounded-family construction of [3, Section 4] with (5). It lists finitely many representatives modulo translations over $\overline K$. Indeed, bounded-degree maps are covered by tuples of forms of a computable common degree; admissibility is a finite jet test in this family. After embedding into $\mathbf C$, classes are countable by their action on integral first homology. The classes are constructible, so there are only finitely many by uncountability and induction on dimension. Quantifier elimination finds representatives over $\overline K$.

For clarity, fix a closed point of $V^0$ of degree $e_0$ with conjugates $c_j$, and normalize a nonconstant representative $g$ to take $c_1$ to zero. By [3, Section 5], admissible shifts $z$ lie in a computable proper closed subset of $A_{\overline K}$. A general translate meets a smooth marked component transversely somewhere, since a nonzero tangent vector in the image of the differential of $g$ cannot be tangent to every component of the ample divisor $D$. For a $K$-defined map $f=g+z$,
$$
 \sum_j f(c_j)=[e_0]z+\sum_jg(c_j)\in A(K).
$$
The finite morphism in $z$ takes the closed subset to a proper closed subset; adjoin all its conjugates. The first paragraph of this section computes its $K$-points. Solve finite fibers, test descent and check the original divisorial conditions on all of $V$ as in [3, Section 5]. This completes the proof of Theorem 2.

All searches use arithmetic over the presented fields, finite extensions, elimination, resolution by enumerating and checking blowup sequences, sections of line bundles and the effective number-field theorem [2]. The input assumptions are promises. In particular no decision procedure for simplicity or general type is required.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. F. Bartsch, [On the finiteness of maps into simple abelian varieties satisfying certain tangency conditions](https://doi.org/10.1112/blms.70119), Bull. London Math. Soc. 57 (2025), 2723–2730.
2. OpenAI, [Vojta's conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
3. A. Kravatskiy, [Computing maps to abelian varieties with prescribed contacts over number fields](https://opensmallproblems.github.io/notes/abelian-effective-maps/), OpenSmallProblems, Sections 2–5.
4. D. Abramovich, [Subvarieties of semiabelian varieties](https://www.numdam.org/item/CM_1994__90_1_37_0.pdf#page=3), Compositio Math. 90 (1994), Theorem 3.
5. A. Kravatskiy, [Effective exceptional sets for contact conditions on abelian varieties](https://opensmallproblems.github.io/notes/abelian-contact-exceptional/), Sections 5–6.
6. G. Bresciani, [On the Bombieri–Lang conjecture over finitely generated fields](https://arxiv.org/pdf/2012.15765#page=3), Theorems A–C.
7. D. Goel, [The Skolem problem is decidable in every finitely generated commutative ring](https://hexagonmath.org/pdf/2612.01979v1#page=5), Theorem 1.
8. OpenAI, [Theorem C and its effectivity qualification](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L409-L430), [vertical adjustment and specialization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L7061-L7150).
