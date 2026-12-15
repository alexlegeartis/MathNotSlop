# Effective exceptional sets for contact conditions on abelian varieties

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

We compute the smallest closed exceptional set for a class of local intersection conditions on an abelian variety. Outside the boundary, this is exactly the union of the images of nonconstant entire curves satisfying the same conditions. Through each exceptional point there is a suitable abelian translate, and only finitely many subgroup directions are needed. A directional interpolation argument gives a terminating search for them without an initial bound on their degrees. Using OpenAI's effective truncated Vojta inequality, we bound heights off this exact locus by a computable multiple of one plus the logarithmic root discriminant, uniformly over extensions of bounded degree. The result applies to strong and weak Campana points and to divisibility conditions, with possibly singular boundary.

## 1. Contact conditions

Let $A\hookrightarrow\mathbf P^N$ be a positive-dimensional abelian variety over a number field $k$, and let $D_1,\ldots,D_t$ be nonzero effective Cartier divisors over $k$ with reduced ample sum $D$. Put $U=A\setminus D$. Let $M\subseteq\mathbf N^t$ contain $0$, be closed under addition and contain none of the coordinate vectors. Here $\mathbf N$ includes zero. Assume a membership algorithm for $M$, not necessarily finite generation.

Throughout, subgroups indexing translates are connected abelian subvarieties. For a smooth integral variety $T$ mapping to $A$ with image meeting $U$, call the map **admissible** if each prime divisor $W$ of $T$ has
$$
 a_W=(\operatorname{ord}_W(D_i|_T))_{i=1}^t\in M. \tag{1}
$$
We use geometric prime divisors. For a holomorphic map from the complex plane use its orders at individual points. Over $\bar k$, let $Z$ be the closure in $A$ of the union of positive-dimensional translates $x+H$ admissible under inclusion, with $H$ an abelian subvariety. The whole variety is not admissible. The locus descends to $k$.

Fix an explicit proper model with the marked divisors over $\mathcal O_{k,S}$, where $S$ is a finite set containing the archimedean places. An **admissible point** over a finite extension $F/k$ is a point $P\in U(F)$ whose vector of intersection orders against the marked divisors belongs to $M$ at each finite place of $F$ not above $S$. We can discard finitely many additional primes for an upper bound. Thus after spreading out we may always use Cartier equations there.

**Theorem 1.** The following statements hold.

1. The proper closed subset $Z$ is computable. One can compute finitely many positive-dimensional proper abelian subvarieties $H_j$ over $\bar k$ such that for $x\in U(\mathbf C)$,
$$
 x\in Z \quad\Longleftrightarrow\quad
 x+H_j\text{ is admissible for some }j. \tag{2}
$$
2. The points in (2) are exactly those in $U(\mathbf C)$ lying on the image of a nonconstant admissible entire curve.
3. Given $r\ge1$, the model and $S$, one can compute $C>0$ such that every admissible $P\notin Z$ over $[F:k]\le r$ satisfies
$$
 h_{\mathbf P^N}(P)\le C(1+d(F)),\qquad
 d(F)=\frac{\log|\operatorname{Disc}F|}{[F:\mathbf Q]}. \tag{3}
$$
4. Every closed locus off which bounds (3) hold for all such data contains $Z$. Even finiteness for each fixed $F$ and $S$ off the locus suffices for this inclusion.

Here a complex embedding of $k$ is fixed. The list in (2) supplies witnesses through points; it need not list every admissible translate. The constant depends on $r$, and no practical running time is asserted. Only part 3 uses the arithmetic inequality [1].

For $m_i\in\mathbf Z_{\ge2}\cup\{\infty\}$ the strong Campana condition allows $a_i=0$ or $a_i\ge m_i$ for each $i$. For this choice, parts 1 and 3 imply both assertions in the recent formulation [2, Conjecture 5.2], including in dimension at least three. The weak condition allows $a=0$ or $\sum_i a_i/m_i\ge1$, with $1/\infty=0$. The Darmon condition asks for $m_i\mid a_i$ at finite weights and $a_i=0$ at infinite weights. These give different monoids and in general different exceptional sets. When all weights are infinite in the strong condition, ampleness gives $Z=\varnothing$.

Goel [2] treats simple abelian varieties and ordinary integral points with different arithmetic inputs. Qualitative degeneracy and hyperbolicity results for abelian orbifolds precede this formulation: see Campana, Darondeau and Rousseau [3, Theorem 1.5] and Javanpeykar and Rousseau [4, Section 3]. We use the second main theorem of Noguchi, Winkelmann and Yamanoi [5] for part 2. Infinitesimal tests for the ordinary Mordell exceptional locus and the structure of subvarieties of abelian varieties go back in particular to Abramovich [6]. The contributions here are the computation of the exact exceptional set and a uniform bounded-degree height bound off that set. The computation does not use the second main theorem.

## 2. Fixed directions and finite jets

For $0\ne H\subseteq A$ an abelian subvariety let
$$
 U_H=\{x\in U:x+H\text{ is admissible}\}.
$$

**Lemma 2.** The set $U_H$ is a proper relatively closed subset of $U$, computable from $H$.

*Proof.* Work over $\mathbf C$. For $x\in U$ each $D_i$ restricts to an effective Cartier divisor on $x+H$, possibly empty. The vector of orders of its local equations at any point, measured in powers of the maximal ideal of the smooth translate, is a sum of the prime-divisor vectors in (1) with nonnegative integer coefficients. This follows by local factorization and additivity of order in a regular local ring. Conversely the vector at a general point of each component is that component's vector. Thus membership can be checked at all points using these local orders.

For each $i$ and $l\ge1$, requiring the local order at $y$ of $D_i|_{x+H}$, translated back to $H$, to be at least $l$ defines a closed set in $(x,y)\in U\times H$: all derivatives of order below $l$ in the $H$ direction must vanish. These sets descend with $l$ and have empty intersection since no translate lies in the divisor. Noetherianity gives a uniform bound. The derivatives can be taken using a basis of invariant vector fields, in characteristic zero. Search until the common zero set is empty. Now quantifier elimination over algebraically closed fields, using the finitely many relevant membership tests, gives a constructible description.

To see closedness, suppose $x_\nu\in U_H$ tends to $x\in U$. Choose a general smooth point on one component of the restricted support at $x$, and a small transverse analytic disk in $H$ meeting no other component and with boundary disjoint from the support. Choose local equations in the family near this disk. The vector of numbers of zeros on the disk, with multiplicity, is the component vector at $x$. By the argument principle it is unchanged for large $\nu$. For $x_\nu$ it is a sum of allowed vectors. Even when the disk meets several components at the same point, local factorization adds all their vectors, each multiplied by the nonnegative order of the corresponding local defining equation on the disk. Thus $x\in U_H$. A constructible set closed in the complex topology is Zariski closed. In the strong case one can also project the open subset of the relative divisor where its positive fiber multiplicity is below the weight: this is an open map since the relative divisor is flat of finite presentation by the fiberwise Cartier criterion [7].

Finally, the restriction of the ample sum to a positive-dimensional fiber of $A\to A/H$ is ample. At least one geometric component of $D$ dominates the quotient, and on a general fiber the restriction of $D$ is generically reduced, by generic smoothness on the smooth parts of the dominating components and dimension on the remaining loci. Thus a coordinate vector occurs there, proving properness. $\square$

We will use two elementary facts. Every abelian subvariety of $A_{\mathbf C}$ is defined over $\bar k$: its torsion is Zariski dense and consists of $\bar k$-points. Indeed the torsion is dense already in the complex topology, and the linear equations defining each homogeneous piece of the vanishing ideal of these points have coefficients in $\bar k$. These subgroups are countable in number and can be enumerated by checking subvarieties over $\bar k$ for irreducibility, the identity and closure under addition and inversion.

Also, a countable constructible cover of the complex points of a variety over $\mathbf C$ has a finite subcover. An irreducible variety cannot be a countable union of proper closed subsets: reduce on an affine open by Noether normalization to affine space and use algebraically independent coordinates over the countable field generated by all coefficients. Some member therefore contains a dense open subset, and induction on dimension finishes the proof. Apply this component by component.

For $v\ne0$ in the Lie algebra of an abelian variety $B$, write $\operatorname{ord}_{y,v}s$ for the order at zero of a section along $z\mapsto y+\exp_B(zv)$. Orders may be infinite. Vanishing to a given order is a closed algebraic condition on $y$, the direction $[v]$ and the projective class of $s$ in a fixed finite-dimensional space of sections. Indeed one uses the successive invariant derivatives of a local representative; joint vanishing is invariant under changes of frame.

**Lemma 3.** For a fixed nonzero finite-dimensional space $V$ of sections of a line bundle on $B$, there exist finitely many proper abelian subvarieties $B_j\subsetneq B$ and an integer $c\ge1$ such that
$$
 \operatorname{ord}_{y,v}s\le c\quad
 (y\in B,\ 0\ne s\in V,\ v\notin\bigcup_j\operatorname{Lie}B_j,\ v\ne0).
$$

*Proof.* The directions allowing some order above $c$ form a closed set by projectivity of $B\times\mathbf P(V)$. These sets stabilize. At each direction in the stable set a single pair $(y,[s])$ realizes infinite order, by the same descending-chain argument on the fiber. The Zariski closure of $\exp_B(\mathbf Cv)$ is a positive-dimensional connected algebraic subgroup. Its translate lies in the zero divisor of $s$, so the subgroup is proper. The stable set lies in a countable union of the corresponding projectivized Lie algebras, hence in a finite subunion. $\square$

## 3. Directional interpolation and the search

Fix $x\in U(\mathbf C)$ and an abelian subvariety $B\subseteq A$ of dimension $b>0$. On $B$ write the pullbacks by $y\mapsto x+y$ as
$$
 D_i(x)=\sum_j a_{ij}F_j .
$$
Initially take the $F_j$ to be the distinct prime divisors occurring. Put
$$
 R=\sum_{a_j\notin M}F_j,\qquad
 G=\sum_{a_j\in M}F_j,\qquad a_j=(a_{ij})_{i=1}^t .
$$
If the connected stabilizer $B_0$ of $R$ has positive dimension, then $x\in U_{B_0}$. Indeed $B_0$ misses $R$ since $0\notin R$, and all other component vectors are allowed. This includes $R=0$. Otherwise $R$ is ample. For the ampleness criterion, if $L$ is an effective divisor with finite stabilizer, the sums
$$
 (L+a)+(L+b')+(L-a-b')
$$
belong to $|3L|$ by the theorem of the square [8]. They have no common point. Two points in the same fiber of the complete linear system belong to exactly the same translates of $L$: any translate separating them can be completed by two others avoiding the second point. Their difference therefore stabilizes the support, whose connected stabilizer fixes every component. The morphism has finite fibers, proving ampleness.

**Lemma 4.** In the ample case one can certify that every positive-dimensional abelian subvariety $H\subseteq B$ with $x\in U_H$ is contained in a member of a finite list of proper abelian subvarieties of $B$.

*Proof.* Exclude the Lie algebras of the connected stabilizers of the components of $R$, all proper. For every remaining direction let
$$
 Y_v=\{y\in R:\operatorname{ord}_{y,v}R\ge2\}\ \cup\ (R\cap G)
$$
with reduced structure. It has codimension at least two in $B$. Indeed on a prime component the first derivative vanishes identically along its smooth locus only if the invariant vector field is tangent there. Its local flow then preserves the component, by analytic continuation, so $v$ belongs to the Lie algebra of the stabilizer.

Use Lemma 3 for the defining section of $R$, excluding further proper subgroups and obtaining the bound $c$. Choose $d$ large and put $q=cd+1$. For each remaining $v$ there is a nonzero section
$$
 s_v\in V=H^0(B,\mathcal O_B(dR)),\qquad
 \operatorname{ord}_{y,v}s_v\ge q\quad(y\in Y_v). \tag{4}
$$
Indeed the dimension of $V$ grows as a positive constant times $d^b$. On $R$ the first directional derivative of a defining section of $R$ is a well-defined section of $\mathcal O_R(R)$. Multiply it by the defining section of $G$ (by $1$ if $G=0$). This cuts out a scheme $J_v$ supported on $Y_v$, with ideal $\mathcal O_R(-R-G)$ on $R$: the product is a nonzerodivisor because $R$ is reduced and the section does not vanish identically on any component. Impose the successive derivative vanishings scheme-theoretically on $J_v$. On the space where all lower derivatives vanish, the derivative of order $l$ restricts to a section of $\mathcal O_{J_v}(dR)$, since all terms involving a derivative of a transition function vanish. The restriction sequence on $R$ and Serre vanishing give $h^0(J_v,\mathcal O_{J_v}(dR))=O(d^{b-2})$ uniformly in $v$: the difference of the two fixed Hilbert polynomials has degree at most $b-2$. This bounds the dimension lost at each of $q$ steps. If $b=1$ the scheme is empty. Since $q=O(d)$, (4) follows, and we take $\dim V\ge2$. Apply Lemma 3 to $V$, adding its excluded subgroups to the list and obtaining an order bound $N$ for nonzero sections at $0$.

Suppose $H$ is not contained in any listed subgroup and $x\in U_H$. Choose $v\in\operatorname{Lie}H$ outside the excluded Lie algebras and transverse at a general point of each prime component of $R|_H$. Such a choice is possible: the Lie intersection with each excluded space is proper, and for each component it suffices to avoid the tangent hyperplane at one suitable smooth point. At every $y\in H\cap R$ we have $y\in Y_v$. Otherwise a single disallowed component meets $H$ with a simple transverse contact, and there is no other component at $y$. This contradicts (1).

If $R|_H$ is nonempty, each prime multiplicity is at most $c$ by transversality and the order bound $c$. The section $s_v|_H$ is nonzero by the order bound $N$. At general points of each component of $R|_H$ its order along $v$ is at least $q$, so its divisor contains $q(R|_H)_{\rm red}$. Intersecting with the appropriate power of any ample class on $H$ gives
$$
 q\deg (R|_H)_{\rm red}
 \le d\deg R|_H
 \le dc\deg (R|_H)_{\rm red},
$$
a contradiction. If $R|_H$ is empty, the line bundle restricts trivially. A nonzero section from $V$ vanishing at $0$ then vanishes identically on $H$, again contradicting the order bound $N$. $\square$

**Turning the lemma into an algorithm.** For fixed $B$ run the following search over all of $U$. Include the sets $U_H$ of Lemma 2 for all positive-dimensional $H\subseteq B$, including $B$. Also include the sets of $x$ admitting the following finite certificates:

1. An equality $D_i(x)=\sum_j a_{ij}F_j$ of effective Cartier divisors for each $i$, with fixed nonnegative integer coefficients and nonzero columns. Define $R,G$ by the column test above.
2. A list of proper positive-dimensional subgroups $B_j\subsetneq B$, integers $c,d,N\ge1$ and at least two linearly independent sections spanning a space $V\subseteq H^0(B,\mathcal O_B(dR))$.
3. For every nonzero $v$ outside the listed Lie algebras, the order of $R$ along $v$ is at most $c$ at every $y$, every nonzero member of $V$ has order at most $N$ at $0$ along $v$, and (4) holds with this $V$ and $q=cd+1$.

For the certificate it is unnecessary to check primeness of $F_j$, ampleness of $R$ or completeness of $V$. Indeed the contradiction in the last two paragraphs of Lemma 4 uses only the displayed tests. At a point of $R$ with first-order contact and outside $G$ exactly one summand defining $R$ has a zero there, and its restriction has order one. This explains why even a nonprime presentation certifies the conclusion.

These sets can be enumerated as constructible sets over $\bar k$. Use finite principal open covers refining fixed affine charts, with bounded polynomial degrees for the open sets, local equations, transition units and their inverses and local representatives of the sections. Enumerate all bounds. The coefficients of these polynomials are existential variables, not an enumeration of complex numbers. Regularity is certified by denominators invertible on the stated opens; equality of Cartier divisors uses local units. The covering, compatibility, nonvanishing as a section, linear independence and finite derivative conditions are first-order tests over algebraically closed fields. In particular (4) is a universal quantifier over $v$, then an existential one over section coefficients, then a universal test on $y$. Membership in $M$ is called only on the fixed integer columns. This describes genuine certificates and includes every presentation needed for existence after refining the charts.

By Lemma 4 and the stabilizer alternative these sets cover $U(\mathbf C)$. The countable-cover observation gives a finite subcover. Quantifier elimination detects when an initial finite collection covers. Keep its direct witnesses $H$ and repeat the procedure for the finitely many proper $B_j$ in its certificates; an empty list needs no recursion. The dimension decreases. Starting at $B=A$, we thus compute a finite list of $H$ such that every admissible translate through $x$ implies $x\in U_H$ for some listed $H$. Conversely each such membership gives an admissible translate. No witness is $A$ since $U_A$ is empty.

This finite union is proper and closed in $U$ by Lemma 2. The algebraic points are dense in it after extension to $\mathbf C$, and the witnesses are defined over $\bar k$. Taking the closure in $A$ gives exactly $Z$ and (2). Equations over $k$ are obtained by descent, for example by intersecting the finitely many conjugates of the computed closed set.

## 4. Entire curves

A point of $U_H$ lies on an admissible nonconstant entire curve: take $x+\exp_H(zv)$ for any nonzero $v$ in the Lie algebra. The curve is not contained in the boundary since it passes through $x$, and its local order vectors are nonnegative integer combinations of the allowed prime vectors.

Conversely let $f:\mathbf C\to A$ be a nonconstant admissible entire curve meeting $U$. Its Zariski closure is a translate $T$ by Bloch–Ochiai [4, Theorem 3.5]. Form $R,G$ on $T$ as in Section 3, using actual prime components. If the connected stabilizer of $R$ is positive-dimensional, the stabilizer alternative applies through every point in $T\cap U$, as required. Otherwise $R$ is ample. Let $Y=(R\cap G)_{\rm red}$, of codimension at least two (possibly empty). Every simple contact of $f$ with $R$ must belong to $Y$, since otherwise its vector would be disallowed. Hence the counting functions satisfy
$$
 2N^{(1)}_f(R)\le N_f(R)+N^{(1)}_f(Y).
$$
The first main theorem gives $N_f(R)\le T_f(R)+O(1)$. Apply [5, (1.4) and Theorem 5.1, (5.2)] at jet order zero on $T$, identifying the translate with an abelian variety. For any $\delta>0$, outside a set of radii of finite Lebesgue measure,
$$
 N^{(1)}_f(Y)\le\delta T_f(R)+O(1),\qquad
 N^{(1)}_f(R)\ge(1-\delta)T_f(R)-O(1).
$$
In fact (5.2) bounds even the untruncated count for $Y$. One may take the ample $R$ as the reference characteristic, and there is no boundary at infinity since $T$ is projective. Taking $\delta<1/3$ contradicts the unbounded characteristic of $f$. This proves part 2.

**Corollary 5 (pointed curves).** For $x\in U(\mathbf C)$, the following are equivalent.

1. $x\notin Z$.
2. For every fixed smooth connected quasi-projective complex curve $C$ and $c\in C$, there are only finitely many admissible algebraic maps $f:C\to A$ with $f(c)=x$.

*Proof.* Every such map extends to the smooth projective completion $\bar C$ by properness. Write $A(\mathbf C)=V_A/\Lambda$ with $V_A$ the Lie algebra and $\Lambda$ the period lattice. The derivatives are global forms in $H^0(\bar C,\Omega^1_{\bar C})\otimes V_A$. Their periods on a basis of homology belong to $\Lambda$ and determine the forms: zero periods give a global holomorphic primitive on a compact curve. Thus a bounded set of forms supplies only finitely many maps, since the base value is fixed.

If there are infinitely many maps, choose a sequence with forms of unbounded norm. In a disk on $C$ centered at $c$ write
$
 f(z)=x+\exp_A\left(\sum_{j\ge1}a_{f,j}z^j\right).
$
For some fixed $l$, the first $l$ coefficients determine a form in this finite-dimensional space, by the identity theorem and stabilization of kernels. Along a subsequence $\rho_f=\max_{1\le j\le l}\|a_{f,j}\|^{1/j}$ tends to infinity. The forms have norm $O(\rho_f^l)$ by finite-dimensionality. Passing to a further subsequence, the normalized coefficients $a_{f,j}/\rho_f^j$ for $j\le l$ converge and at least one limit has norm one. On every fixed compact disk in the rescaled variable the omitted tail is $O(\rho_f^l\rho_f^{-l-1})$, by applying the Taylor estimate to a fixed basis. Hence $f(z/\rho_f)$ converges locally uniformly to $x+\exp_A(P(z))$ for a nonconstant polynomial $P$. This entire curve is admissible: it meets $U$ at zero, and the same disk argument as in Lemma 2 preserves each order vector as a sum of allowed vectors. Part 2 of Theorem 1 forces $x\in Z$.

Conversely if $x\in Z$, choose $H$ as in (2). There is a smooth projective curve $C\subseteq H$ through $0$, taking $H$ itself in dimension one and a general smooth complete intersection through $0$ (or its component there) otherwise. With $c=0$, all maps $y\mapsto x+[n]y$ for positive integers $n$ are admissible by (1) and local factorization; none has image in the boundary. They are distinct by their differentials at $0$. Thus one fixed pointed curve violates condition 2. $\square$

## 5. A big divisor on each remaining subvariety

We prove (3) by descent on dimension. At each stage take a positive-dimensional geometrically integral closed subvariety $X$ of $A$ not contained in $D\cup Z$, over a number field containing its data. We first construct a suitable smooth model. Put $W=\operatorname{Stab}^0(X)$, let $V$ be the image of $X$ in $A/W$ and take a smooth projective resolution $V'\to V$. Since $X$ is saturated under $W$, the inverse image of $V$ is $X$ and $V$ has finite stabilizer. Thus $V'$ is of general type by [6, Theorem 3], with a point allowed. The fiber product
$$
 X'=A\times_{A/W}V',\qquad p:X'\to V'
$$
is smooth projective and birational over $X$. The map $p$ is a torsor under $W$, with trivial relative canonical bundle. In particular $K_{X'}=p^*K_{V'}$. We use an effective canonical divisor on $V'$ obtained from a nonzero top-degree pullback of invariant forms on $A/W$.

On $X'$ form $R,G$ from the pullbacks of the original $D_i$, using distinct geometric prime divisors and the membership test as in Section 3.

**Lemma 6.** $K_{X'}+R$ is big.

*Proof.* When $\dim W=0$ this follows from general type. Otherwise the restriction of $R$ to a general geometric fiber is the reduced sum of the disallowed components there. Indeed vertical components can be avoided and dominating primes have generically reduced general fibers in characteristic zero. Distinct dominating primes share no component in a general fiber, by dimension. Thus each column is inherited unchanged, even when a fiber of one prime splits.

If this restriction had a positive-dimensional connected stabilizer, every point of the fiber outside $D$ would lie on an admissible translate by the stabilizer argument of Section 3. This is impossible on a general fiber since $X$ is not contained in $D\cup Z$. Thus the restriction is ample on a general fiber and also on the geometric generic fiber, by openness of ampleness. This also covers the case where $V'$ is a point.

For any ample divisor $J$ on $X'$, some $lR-J$ has a nonzero section on the generic fiber, by ampleness there and extension of scalars for sections. Viewed as a rational section upstairs it has only vertical poles. The images of these finitely many pole divisors lie in a proper closed subset of $V'$ by properness. A sufficiently large multiple of an ample divisor downstairs has a section vanishing on that subset to enough order to cancel all poles after pullback. Since $K_{V'}$ is big, a multiple $nK_{V'}$ can supply this ample divisor plus an effective one. Hence $lR+np^*K_{V'}-J$ is linearly equivalent to an effective divisor. Both summands before subtracting $J$ are effective, so the result follows by increasing their coefficients to the same integer. $\square$

Choose a projective embedded resolution $\mu:Y\to X'$ by smooth-center blowups of codimension at least two, omitting trivial blowups. Separate the strict transforms $R'$ and $G'$ as well: after simple normal crossings are reached one can blow up the pairwise intersections of components of opposite types, retaining normal crossings and never restoring a separated intersection. Write $E$ for the reduced exceptional divisor. We have
$$
 K_Y=\mu^*K_{X'}+\sum_e\kappa_e E_e,\qquad
 \kappa_e\ge1,\qquad \mu^*R=R'+\sum_e b_e E_e .
$$
Here $K_Y$ is effective, $K_Y\ge E$, and $L=K_Y+R'$ is big: a sufficiently large multiple dominates $\mu^*(K_{X'}+R)$ by the displayed coefficients. Let $H$ denote the pullback of the original projective hyperplane bundle to $Y$. Choose an integer $m>0$ with $mL-H$ big. One can search for a nonzero section of $mL-H-J_Y$ with $J_Y$ a fixed very ample bundle; bigness guarantees termination.

## 6. The height estimate

Put all the data for this stage over a single number field $K\supseteq k$. Remove a fixed finite set of places of $K$ including those over $S$, all archimedean places and all primes needed to spread out the projective models, divisors, maps and their stated identities. In particular $R'$ and $G'$ remain disjoint there, and the pullbacks of the original marked divisors have the given strict and exceptional decompositions. Use compatible proper models for the supplied integral model away from the omitted primes. The excluded places do not depend on the point.

For each effective divisor $B$ used below choose an exact height as follows. Take generating tuples for globally generated bundles $N$ and $N(B)$ with the second tuple including the products of the first tuple by the defining section of $B$. Take the difference of the projective heights. Off $B$, comparison with this subtuple gives nonnegative local terms, by the product formula, and at the retained finite places these are the full intersection orders times the normalized log norms since both tuples still generate. Thus, over any number field $E_1$ containing the data and point,
$$
 h_B(y)\ \ge\ \frac{1}{[E_1:\mathbf Q]}
 \sum_{w\ {\rm retained}}\operatorname{ord}_w(B,y)\log\#\kappa(w).
$$
Use these choices for $E,K_Y-E,R'$ and set $h_L=h_E+h_{K_Y-E}+h_{R'}$. Take $h_H$ to be the pullback projective height. Tensor products of the generating tuples and the Segre embedding give exact sums and differences, so $mh_L-h_H$ is an allowed presentation for $mL-H$ in [1].

Work over the isomorphism open of $Y\to X$ and outside the supports above. For an admissible point $P\in X(F)$, the unique lift $y$ is defined over $E_1=KF$, with $[E_1:K]\le r$. At a retained place the contact vector is still allowed over $E_1$, since a field extension multiplies the vector by its ramification index. If the lift meets $R'$ with order one and misses $E$, then it meets just one disallowed strict component simply and cannot meet $G'$. This gives the disallowed vector of that component, a contradiction. Consequently
$$
 2N^{(1)}_{E_1}(R',y)\le h_{R'}(y)+h_E(y)\le h_L(y). \tag{4a}
$$

Apply [1, Theorem A] to $Y$ with reduced normal crossings boundary $R'$ (possibly empty), big bundle $mL-H$, tolerance $1/(2m)$, degree bound $r$, and the stated model and height presentations. Away from a computable proper closed set, with $F_0=K(y)$, it gives
$$
 h_L(y)\le d(F_0)+N^{(1)}_{F_0}(R',y)
             +\frac{mh_L(y)-h_H(y)}{2m}+C_0 .
$$
The sum of discriminant and truncated count cannot decrease on extending $F_0$ to $E_1$. Indeed a retained contact below persists at every place above it; the local degree formula shows the lost weight is at most the sum of $(e_w-1)\log\#\kappa(w)$ divided by $[E_1:\mathbf Q]$, covered by the different. This step matters since one cannot assume the contact condition descends to $F_0$. Substitution of (4a) now cancels the entire $h_L$ term:
$$
 h_{\mathbf P^N}(P)=h_H(y)\le 2m(d(E_1)+C_0). \tag{5}
$$
Finally $d(E_1)\le d(F)+c_K$ effectively. For instance choose an integral primitive element $\theta$ of $K/\mathbf Q$ with minimal polynomial $p$. The relative different of $F(\theta)/F$ divides the derivative ideal of the minimal polynomial over $F$ at $\theta$, hence divides $(p'(\theta))$ by monic integral factorization. One may take $c_K=[K:\mathbf Q]^{-1}\log|\operatorname{Norm}_{K/\mathbf Q}p'(\theta)|$.

The omitted loci in $X$ consist of the complement of the isomorphism open and the images of proper closed subsets of $Y$. These images are closed by properness and proper by dimension. Repeat on their geometric irreducible components not contained in $D\cup Z$, enlarging the auxiliary field for each stage as necessary. Dimension drops; for a zero-dimensional component bound the finitely many projective heights directly. The maximum of the resulting bounds proves (3). The construction does not require an all-degree inequality.

All fixed data at each step are computable by elimination, finite field extensions and searches with algebraic certificates. Stabilizers are computed from the translation action. Quotients exist by [9] and can also be found by enumerating projective group varieties and smooth surjective homomorphisms with the specified kernel. Resolutions can be obtained by [10] or by enumerating and checking blowup sequences. Generating sections, nonzero sections and the required identities can be sought on finite affine charts. Spreading out uses the finitely many primes needed for these certificates and model comparisons, obtained by clearing denominators and removing the remaining closed failure loci over the arithmetic base. All inputs to [1] are thus finite.

## 7. Minimality

Let $T$ be any admissible positive-dimensional translate over $\bar k$. Over some finite extension $F$ it is defined and has Zariski-dense rational points. For the latter assertion, translate to the subgroup and construct finitely many algebraic points generating a dense subgroup. Any positive-dimensional abelian variety has algebraic points of infinite order: a generically finite map to projective space supplies infinitely many points of bounded degree, whereas the torsion points of bounded degree are finite by the canonical height and Northcott's theorem. While the identity component of the closure of the generated group is proper, take such a point on the quotient and lift it over $\bar k$. The dimension of the closure strictly increases. Adjoin the coordinates of the finitely many points and the translating point.

Enlarge $F$ to split the restricted divisors and enlarge $S$ to spread out their decompositions, the inclusion of $T$, and proper models. For every $P\in(T\cap U)(F)$ the orders outside $S$ are sums of the allowed component vectors with nonnegative integer coefficients. Thus all these points are admissible for these fixed data. Off any closed set not containing $T$ they remain dense and in particular infinite. Northcott's theorem proves part 4. This proves minimality across all fields and sets of allowed places, not necessarily for a single prescribed field and model.

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. OpenAI, [Vojta's conjecture and strong Bombieri–Lang, Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271), preprint, 11 December 2026.
2. D. Goel, [Effective Campana and Faltings–Siegel bounds on abelian varieties](https://hexagonmath.org/pdf/2612.01144v1#page=24), Hexagon 2612.01144v1, Sections 1 and 5.3.
3. F. Campana, L. Darondeau and E. Rousseau, [Orbifold hyperbolicity](https://arxiv.org/pdf/1803.10716#page=6), Theorem 1.5.
4. A. Javanpeykar and E. Rousseau, [Albanese maps and fundamental groups of varieties with many rational points over function fields](https://eroussea.perso.math.cnrs.fr/albanese.pdf#page=13), Section 3.
5. J. Noguchi, J. Winkelmann and K. Yamanoi, [The second main theorem for holomorphic curves into semi-abelian varieties II](https://arxiv.org/pdf/math/0405492#page=2), Main Theorem and [Theorem 5.1](https://arxiv.org/pdf/math/0405492#page=21).
6. D. Abramovich, [Subvarieties of semiabelian varieties](https://www.numdam.org/item/CM_1994__90_1_37_0.pdf#page=3), Compos. Math. **90** (1994), 37–52.
7. The Stacks Project, [Relative effective Cartier divisors](https://stacks.math.columbia.edu/tag/056P).
8. J. S. Milne, [Abelian varieties](https://www.jmilne.org/math/xnotes/AVs.pdf#page=9), Theorem 6.7 and Remark 6.9.
9. M. Brion, [Some structure theorems for algebraic groups](https://www-fourier.univ-grenoble-alpes.fr/~mbrion/course_fin.pdf#page=19), Theorem 2.7.2.
10. J. Włodarczyk, [Simple Hironaka resolution in characteristic zero](https://arxiv.org/pdf/math/0401401#page=2), Theorems 1.0.1 and 1.0.2.
