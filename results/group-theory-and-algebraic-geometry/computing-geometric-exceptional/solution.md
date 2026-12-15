# Computing the geometric exceptional locus in strong Bombieri–Lang

**Alexey Kravatskiy** · OpenSmallProblems · 15 December 2026

## Abstract

For a projective pair of log general type over a presented finitely generated field of characteristic zero, we give an algorithm to compute the geometric exceptional locus: the union of the boundary and all positive-dimensional subvarieties not of log general type relative to that boundary. It also returns a positive rational lower bound for the uniform pseudoeffective slope in the height inequality. Over a number field this makes the bounded-degree height inequality effective on the exact geometric open. Over each specified finitely generated extension one can list all integral sections on that open for a given model, and all rational points there if the boundary is empty. The proof uses OpenAI’s preprints on Vojta’s conjecture, minimal models and log abundance. It replaces the choice of a minimal family of counterexamples by a terminating recursion on incidences, makes the hypersurface cutoff computable and recognizes non-big log adjoints by finite certificates.

## 1. The result and its inputs

Use the definitions of [V, lines 370–401]. We write $K$ for a presented finitely generated field over $\mathbf Q$, $k=\overline K$, and $X/K$ for a geometrically integral projective variety of positive dimension, with a proper closed subset $D$. We use reduced supports. For each integral positive-dimensional $Y\subset X_k$ not contained in $D_k$, take a projective resolution $f:V\to Y$ with $S=(f^{-1}D)_{\rm red}$ a simple normal crossings (SNC) divisor; the composite to $X_k$ is also denoted by $f$. Call $Y$ good if $K_V+S$ is big. Put

$$
E(X,D)=D_k\ \cup\! \bigcup_{Y\ \mathrm{not\ good}}Y,\qquad U=X_k\setminus E(X,D).
$$

This is the geometric definition, not the exceptional subset from an arithmetic inequality. For an ample $H$ and good $X_k$, let

$$
\tau=\inf_{Y,f:\, Y\cap U\ne\varnothing}
 \sup\{t\ge0:K_V+S-t f^*H\ \mathrm{is\ pseudoeffective}\}.
$$

**Theorem 1.** There are terminating algorithms as follows.

1. Decide whether $X_k$ is good and compute equations over $K$ for the reduced set $E(X,D)$. When $X_k$ is good, this set is proper and the algorithm computes a rational $b>0$ with $b\le\tau$. The output works also after extension of algebraically closed fields.
2. Suppose $X_k$ is good and $K$ is a number field. With the explicit model, finite set of excluded places $\Sigma$ and height conventions of [V], given $r\ge1$ and any rational $0<c<\tau$, compute $C$ such that, for $x\in U(k)$, $F=K(x)$, $[F:K]\le r$,

$$
c\,h_H(x)\le d(F)+N^{(1)}_{\Sigma}(D,x)+C.
$$

In particular take $c=b/2$ without an extra promise.
3. If $X_k$ is good, list the integral sections specified in Theorem 5. If $D$ is empty, list all of $U(L)$ for each specified finitely generated extension $L/K$.

This is a proof via reduction. We use the arithmetic and geometric results of [V], the Witt zero estimate of [W] and the separate minimal-model and log-abundance inputs [M, A]. We do not compute the exact value of $\tau$ or assert a useful complexity bound. The qualitative theorems are [V, Theorems B and C]. Lines 457–460 of that reference explicitly distinguish them from computing this particular locus and effective finiteness there. We use the proof of its geometric estimates, not just existence of an unspecified cutoff.

All algebraic data are given by finite equations, maps, bundles with transition functions and generating tuples as needed. A field can be given as the function field of a smooth geometrically integral projective model over a number field. We use exact arithmetic, factorization, elimination and normalization over such fields, their finite extensions and their effective algebraic closures. Over an algebraic closure one works at all times with finite extensions. We can replace an ample bundle by an embedded multiple, scaling the coefficient back on return.

Here are conventions on effectiveness used below. Integral components, dimensions, images up to constructible decomposition, and fiber dimensions are computed by elimination. A projective resolution or a modification with specified smoothness, birationality and SNC requirements can be found by enumerating finite diagrams, including inverse maps on dense opens, testing the equations and Jacobian conditions. Termination follows from resolution in characteristic zero. Auxiliary very ample bundles can be supplied by embeddings. Cohomology in a fixed degree on a projective scheme is computable by graded free resolutions on projective space; intersection numbers of the bundles below can equivalently be computed from Hilbert polynomials. To spread such finite data from a geometric generic fiber, first pass to a finite extension and normalize the base in it. Clear denominators, keep dense inverse charts and section identities, and shrink to retain the required ranks, smoothness and proper intersections. In cohomology calculations one can spread the graded resolutions with exactness and flat kernels on a dense open (generic freeness, or Gröbner division with fixed leading terms), then shrink for the finite matrix ranks. Geometric integrality of smooth projective fibers can be retained by requiring nonemptiness and $h^0(\mathcal O)=1$. Removing the image of the remaining bad set under finite normalization gives an effective dense base open. This procedure does not require a decision algorithm for positivity of general line bundles.

## 2. Deciding bigness of a log adjoint

**Lemma 2.** On a smooth integral projective $V/k$ of dimension $n>0$ with reduced SNC divisor $S$, bigness of $L=K_V+S$ is decidable.

**Proof.** Run three searches in parallel.

* For a fixed very ample $J$, a nonzero section of $mL-J$ for some $m>0$ certifies bigness; such a section exists in the big case.
* Search for a smooth projective modification $\mu:T\to V$ and $n-1$ very ample classes $J_i$ on $T$ with $\mu^*L\cdot J_1\cdots J_{n-1}<0$. The empty product is allowed for curves. This rules out pseudoeffectivity. If $L$ is not pseudoeffective, [BDPP, Theorems 2.2 and 2.4] gives such a test over $\mathbf C$. Indeed pseudoeffectivity is invariant under algebraically closed extension: it amounts to bigness after adding every positive rational multiple of an ample class, and bigness is detected by dimensions of spaces of sections. Spread the finitely many data of the complex test, including the very ample embeddings and the intersection number, over a nonempty open of a finite type $k$-scheme and specialize at a closed $k$-point.
* Search for a diagram of projective birational morphisms $\mu:T\to V$ and $\nu:T\to Y$ with $T$ smooth, $Y$ normal integral projective, a morphism $g:Y\to\mathbf P^q$ with $\dim g(Y)<n$, a positive integer $m$, and an effective integral $\nu$-exceptional divisor $R$ on $T$, together with an isomorphism

$$
m\mu^*L\simeq \nu^*g^*\mathcal O(1)+R.
$$

Here exceptional means that every prime component maps into codimension at least two. These are finite certificates; in particular the isomorphism can be supplied and checked on charts. Since $Y$ is normal, $\nu_*\mathcal O_T(jR)=\mathcal O_Y$ for $j\ge0$: rational functions with possible poles only above codimension at least two are regular. Projection gives $h^0(V,jmL)=h^0(Y,g^*\mathcal O(j))$, of order $O(j^{\dim g(Y)})$ by the Hilbert polynomial of $g_*\mathcal O_Y$. Thus the certificate proves non-bigness.

For termination in the remaining case, suppose $L$ pseudoeffective but not big. The ordinary log canonical case of [M] gives a birational map to a normal projective log canonical pair $(Y,S_Y)$, extracting no divisors, with $S_Y$ the pushforward, $K_Y+S_Y$ nef and discrepancies nondecreasing. On a common smooth projective resolution choose compatible canonical divisors. The coefficient of $\mu^*L-\nu^*(K_Y+S_Y)$ at each prime is the new log discrepancy minus the old one. It is nonnegative, and vanishes at each prime dominating a divisor on $Y$ since no divisor was extracted and the boundary there is the same. The separate log abundance theorem [A] gives a globally generated Cartier multiple of $K_Y+S_Y$. Clear all denominators. Its morphism has lower-dimensional image, since otherwise the displayed formula would make $L$ big. Hence a certificate of the third kind exists. No step searches for a proof of nefness or requires an effective bound for a semiample multiple. $\square$

In fact, omitting the dimension restriction on $g(Y)$ in the third search and running only the last two searches computes $\kappa(L)$. The negative test gives $-\infty$; in the other case the Hilbert polynomial has degree $\dim g(Y)$ since the pushforward has full support on that image.

## 3. An effective hypersurface cutoff

A marked morphism $f:(V,S)\to(X,D)$ between smooth projective integral SNC pairs has image not contained in the target boundary and $f^{-1}D\subset S$ set-theoretically. It may have extra source boundary. We need the following constructive form of [V, lines 6861–6871].

**Lemma 3.** Consider a smooth projective family of geometrically integral SNC pairs over an integral base of finite type over $k$, with a relative embedding and good geometric generic fiber. On a computable dense base open one can give $d_0\ge1$ and rational $\beta>0$ with the following property. Write $X,D,H$ for any geometric fiber, boundary and hyperplane class. For a marked morphism generically finite onto a positive-dimensional image, either the image lies in a hypersurface section of degree $\le d_0$ not containing all of $X$, or $K_V+S-\beta f^*H$ is pseudoeffective.

**Proof.** We trace the constants in the proof of [V, lines 6853–7360]. The three choices are the negative twist, the size of the jet grid and the degree in the Witt zero estimate. It suffices to arrange finite algebraic data and bounds on the geometric generic fiber and spread them as in §1. All estimates below then apply to each resulting characteristic-zero fiber. Reductions to large primes in the cited proof may still depend on the fiber and on the particular $f$.

### 3.1. Cohomology

Write $n=\dim X>0$ (the zero-dimensional case is vacuous). On a smooth projective modification $\rho:X'\to X$, choose a full flag of subbundles of $\rho^*\Omega_X^1(\log D)$, obtained by resolving a rational section of the flag bundle. For the line quotients $L_i$, choose $d\ge1$, $A$ very ample and $R$ effective with

$$
d\sum_i L_i=d\rho^*(K_X+D)\sim A+\rho^*H+R.
$$

This is a terminating section search by bigness. Write each $L_i=V_i-W_i$ with $V_i,W_i$ very ample. On $X'$ form a finite tree of cuts to dimension zero. At every positive-dimensional node cut properly, once for each generator $A,V_i,W_i$, by a general member of that class. Choose smooth sections on the node by Bertini; different nodes can use different divisors. Find $C_{*}\ge1$ bounding every dimension $h^j(\mathcal O)$ on all nodes, including the root.

On a node of dimension $q$ every sum of $\ell$ signed generators has

$$
h^j\le(q+1)C_{*}(1+\ell)^q .
$$

For $q=0$ use length. Otherwise add the terms one at a time. The exact sequence of the appropriate cut bounds an increase by $h^j$ on the child after a positive step, or by $h^{j-1}$ there before a negative step. Induction and summation give the estimate. The same sequences bound a loss of $h^0-h^1$ in either direction by twice the child bound.

At $\lambda A$ we have $h^0\ge\lambda^n/n!$ by finite projection and $h^1=0$ for $\lambda$ sufficiently large. These statements survive all sufficiently good reductions: for the latter choose a fixed Castelnuovo–Mumford regularity bound in the $A$-embedding by testing the requisite finite vanishings and then spread them. Set $v=\sum_i|z_i|$, $r'=v/\lambda$. Moving at most $2v$ signed steps from $\lambda A$ gives, with $C=4^n(n+1)C_{*}$,

$$
\frac{(h^0-h^1)(\lambda A+\sum_i z_i L_i)}{\lambda^n}
\ \ge\ \frac1{n!}-C\bigl(r'+(r')^n\bigr).
\tag{1}
$$

Indeed the unnormalized loss is at most $4vn C_{*}(1+\lambda+2v)^{n-1}$. Use $1+\lambda+2v\le2\lambda(1+r')$ and, for $n\ge2$, $(1+r')^{n-1}\le2^{n-2}(1+(r')^{n-1})$.

### 3.2. Choosing the jet length and mesh

Choose rational $\eta>0$ with $C(n\eta+(n\eta)^n)<1/n!$. For $m=1,2,\ldots$ put

$$
H_m=\sum_{j=1}^m j^{-1},\qquad M=d(nm+1)/H_m,\qquad
G_i(u)=\left(M\sum_{j=1}^m u_{ij}/j-d\right)^{2n}.
$$

Use the simplex $\Lambda=\{u_{ij}\ge0,\ \sum_{i,j}u_{ij}\le1\}$ in $nm$ coordinates. Find $m$ with $\operatorname{avg}_{\Lambda}G_i<\eta^{2n}$ for each row. This uses only rational arithmetic: the average of $u^\alpha$ is $(nm)!\prod\alpha_{ij}!/(nm+|\alpha|)!$. Termination follows from [V, lines 6607–6630]: the $L^{2n}$ norm of the centered expression is at most $C_{2n}d/H_m$, tending to zero. No value of that unspecified constant enters the test.

Next search for a positive integer $T_0$ clearing the denominator of $M$. Write $\delta=nm^2/(MT_0)$, and choose it at most one and small enough that

$$
(1+\delta)^{nm}\operatorname{avg}_{\Lambda}
 G_i((1+\delta)u)+B_i\delta<\eta^{2n}
\tag{2}
$$

for every $i$, where $B_i$ is an explicit Lipschitz bound in the $\ell^1$ norm on $[0,2]^{nm}$ obtained from the coefficients of the partial derivatives. This search terminates by the strict inequalities at $\delta=0$.

For a prime $p$ write $\lambda=T_0p^m$, $t=M\lambda$. Average over all arrays $e_{ij}\ge0$ of integers with $\sum jp^j e_{ij}\le t$. Their nodes $u_{ij}=jp^j e_{ij}/t$ are a rectangular grid in $\Lambda$. The disjoint half-open cells starting at these nodes cover $\Lambda$ up to measure zero and are contained in $(1+\delta)\Lambda$, since the sum of mesh lengths is at most $\delta$. They have equal volume. For the average at the nodes, integrate over the cells, paying $B_i\delta$; the integral of the nonnegative polynomial on the cells is at most its integral on $(1+\delta)\Lambda$, and the volume of the cells is at least that of $\Lambda$. This proves the bound (2) for the discrete average, uniformly in $p$.

In [V, lines 6905–6960], after the indicated pullback, flag refinement and negative twist by $\lambda(\rho^*H+R)$, the quotients are exactly the bundles in (1), one per array, with

$$
z_i=\sum_j p^j e_{ij}-d\lambda.
$$

Thus $\|r'\|_{2n}\le n\eta$ by the triangle inequality. By (1) the average of $h^0-h^1$ is positive. Superadditivity in a filtration, multiplication by the section of $\lambda R$ and projection give a nonzero logarithmic Witt jet section of energy at most $t$ twisted by $-\lambda H$, as in [V, lines 6971–6976].

### 3.3. Computing the degree

Choose a finite linear projection $h:X\to\mathbf P^n$ of degree $e=H^n$ and a nonzero form $G$ of degree $a\ge1$ on its target satisfying

$$
h^*\operatorname{div} G\ge h^*(x_0=0)+\operatorname{div}(\det dh)+D.
$$

Use the image of the support under the finite map and a sufficiently high power. Choose rational $0<\epsilon<1$ with $a(m+1)\epsilon<1/(2M)$, and put $\beta=1/(2M)$.

The pole and norm calculations [V, lines 6978–7234] now give a nonzero polynomial in $n$ Witt vectors of length $m+1$, of weighted degree at most $A_{m+1}p^m$. Failure of all derivatives of weight below $\epsilon t$ at a jet off $G=0$ forces index at least $\delta_{m+1}p^m$ at its projection, where

$$
A_{m+1}=e(2a+1)MT_0,\qquad \delta_{m+1}=\epsilon MT_0 .
$$

To make the bound explicit use the *multivariate* recursion of [W, lines 1333–1367]. For $j=m+1,m,\ldots,2$, set

$$
u_0=A_j,\quad u_{i+1}=(1+\lfloor u_i\rfloor)u_i\quad(0\le i<n),
\quad A_{j-1}=\left\lceil\frac{2(n+1)}{\delta_j}\right\rceil u_n,\quad
\delta_{j-1}=1 .
$$

At length $j$ the $n$ last-slot eliminations leave index at least $\delta_j p^{j-1}/2$ and degree at most $u_n p^{j-1}$ for sufficiently large primes. Raising to the displayed ceiling and extracting a nonzero Frobenius coefficient gives the new bounds with $p^{j-2}$. At length one, positive index forces ordinary vanishing. Homogenizing that polynomial, multiplying by $G$ and pulling back along the surjective projection gives the valid cutoff

$$
d_0=a+\lceil A_1\rceil .
$$

To clarify precisely what is imported: in the absence of such a form, [V, lines 7238–7360] pulls back a nonzero derivative whose remaining negative twist has size at least $\beta t$. Its first symbol gives pseudoeffectivity on a projective bundle of the fixed class $\xi-\beta\pi^*f^*H$ in reductions. Testing one complete intersection on one modification at a time and using [BDPP] transfers this to characteristic zero; the logarithmic cotangent slope argument there gives $K_V+S-\beta f^*H$ pseudoeffective. Those steps introduce no further restriction on $\beta$ or $d_0$.

The model choices in the proof up to these constants are finite data from §1: the flag, twists, cuts and cohomology tests, finite projection and divisor inclusion. After an effective shrink all can be made on each fiber with the same numbers. Each fiber can subsequently be spread separately to positive characteristic together with the map under test. In particular the algorithm never has to decide how large a prime works simultaneously for all maps or all intersection tests. This proves the lemma. $\square$

## 4. A terminating recursion on incidences

**Lemma 4.** Given a smooth integral projective SNC pair $(X,D)$ over $k$ with $K_X+D$ big and a very ample $H$, one can compute a proper closed $C\subsetneq X$ and rational $b>0$ such that every marked $f:(V,S)\to(X,D)$ generically finite onto a positive-dimensional image meeting $X\setminus C$ satisfies

$$
K_V+S-b f^*H\quad\text{pseudoeffective}.
\tag{3}
$$

The assertion includes maps over algebraically closed extensions.

**Proof.** The new point relative to [V, lines 7381–7482] is the recursion. A node consists of a projective family $p:I\to P$ of finite type, a morphism $e:I\to X$ and a constructible part $G\subset I$ on which $(p,e)$ is quasi-finite at every point. It represents all such maps $f$ admitting a rational lift to a single geometric fiber of $p$, with generic image in $G$ and composite $f$. Start with $I=X$, $P$ a point, $e$ the identity and $G=X$. We seek (3) for the maps represented by a node. Combine finitely many answers by union of their exceptional sets and minimum of their coefficients; decreasing the coefficient is harmless by nefness.

Use lexicographic induction on

$$
(r,\dim I),\qquad r=\max_{a\in P}\dim I_a .
$$

Discard empty nodes. Take closures of the relevant constructible parts, decomposing into reduced irreducible components, always retaining the original condition on $G$ by intersection. This reduces the problem to integral $I$ with $G$ dense. A lift from an integral source factors rationally through a component containing the image of its generic point. Restrictions to closed subfamilies preserve the quasi-finiteness condition. If $r=0$ there is no positive-dimensional image. If $e$ is not dominant add $\overline{e(I)}$ to $C$ and stop this branch.

Otherwise resolve $I$ and the inverse boundary, obtaining $q:T\to I$, with $T$ smooth, $e_T=e q$ and $\Delta=(e_T^{-1}D)_{\rm red}$ SNC. Use Stein factorization of the projective map to $p(I)$, with finite base map $B\to p(I)$. After shrinking the integral base $B$ to a smooth dense open, $T\to B$ is smooth projective with geometrically integral fibers, and $\Delta$ relative SNC. Indeed the geometric generic fiber of the Stein family is connected and generically the family is smooth in characteristic zero; shrink also for the finitely many boundary strata. These operations are effective: the finite algebra in Stein factorization is the coherent pushforward of the structure sheaf, or one can find the factorization on a base open by enumerating finite covers and checking geometric integrality of the resulting generic fiber. Its relative dimension $s$ satisfies $s\le r$ since the maps are generically birational on total spaces and finite on bases.

If $s>0$, we show that the geometric generic fiber $F$ is good, exactly as in [V, lines 7403–7414]. At the generic point the $n=\dim X$ cotangent directions pulled back from $X$ are independent by dominance and span the relative cotangent space by quasi-finiteness of $(p,e)$ there and separability. Complete by $s+\dim B-n$ regular parameter differentials after shrinking. Wedging with these gives a generically nonzero morphism

$$
e_T^*(K_X+D)\longrightarrow K_T+\Delta
$$

via logarithmic differentials. Restricting to $F$ gives the log canonical class there on the right, up to a constant line. The ample part of a Kodaira decomposition on $X$ pulls back to a big class on $F$ by generic finiteness onto its image. The effective part restricts effectively by dominance of $e_T$. This proves the assertion.

Choose a relative embedding with bundle $J$ such that $J-e_T^*H$ is generated on fibers, for instance by the Segre construction with a relative embedding and the given morphism to $X$. Compute $d_0,\beta$ by Lemma 3, shrinking the Stein base as needed. For $s=0$ omit this step.

Retain a dense open $O\subset I$ inside $G$ where $q$ is an isomorphism and its inverse lies above the final good base open. All lifts whose generic image is outside $O$ are handled by the node on $I\setminus O$, with bound $r$ unchanged or decreased and total dimension strictly smaller. This also handles all previously removed parameters. For a lift meeting $O$, the rational inverse gives a lift to a single Stein fiber: the Stein base is finite over the original parameter, and the source is integral over an algebraically closed field. There are no such positive-dimensional maps when $s=0$.

For $s>0$ resolve the rational lift to a morphism $V'\to T_a$ on a modification $\ell:V'\to V$. Use as SNC boundary $S'$ the reduced total inverse boundary of $S$ together with exceptional divisors, taking a further resolution if needed. This is marked, since the composite to $X$ equals $f\ell$, and the map is generically finite onto its image because the composite is. If Lemma 3 gives the numerical bound, replace $J$ by $e_T^*H$ by nefness and push down to $V$ to get (3) at $\beta$. Indeed $\ell_*S'=S$ and the canonical divisors agree by pushforward. Pseudoeffectivity descends: perturb the upstairs rational class by a small pullback of an ample class, which is big, push effective multiples of the resulting big class down, and pass to the limit.

Otherwise the lifted image lies in a proper hypersurface section in this fiber of degree $j\le d_0$. For each $1\le j\le d_0$ take parameters $(a,[F_j])$ in the product of the good Stein base open and the projective space of forms of degree $j$, excluding forms identically zero on $T_a$. This is open by openness of the smooth family applied to the locus of nonvanishing. The universal incidence

$$
I_j=\{(z,[F_j]): z\in T_a,\ F_j(z)=0\}
$$

is projective over these parameters and has maximum fiber dimension at most $s-1$, since every fiber $T_a$ is integral. Its evaluation is $e_T(z)$; require $q(z)\in O$ and $z$ in the designated isomorphism open. At such points evaluation together with the parameters is quasi-finite, since a fixed new parameter also fixes the old one and the lift projects isomorphically into $O$. Each remaining map is represented by one of these nodes. Their first induction coordinate is strictly smaller, regardless of total dimension. This finishes the recursion, including all base changes. Empty branches can take coefficient one and empty exceptional set. A finite union of proper closed subsets of integral $X$ is proper. $\square$

## 5. Recovering the exact locus

Start with $D_k$ in the output. Process an integral closed $Y\subset X_k$ not contained in $D_k$, starting with $X_k$ itself. Ignore dimension zero. Take a resolution $f:V\to Y$ as in §1 and use Lemma 2. If $Y$ is not good, include the whole of $Y$ and stop that branch. Otherwise apply Lemma 4 on $(V,S)$ with a very ample class $J$ such that $J-f^*H$ is generated. Retain its coefficient, but **do not include its discarded locus in the output**. Instead process the components of the union of its image and the complement of the birational isomorphism open of $f$. This union is closed proper in $Y$ by projectivity and dimension.

Every positive-dimensional $Y'\subset Y$ meeting the remaining open is good: resolve its rational lift to $V$ starting from any resolution of $Y'$ as in §1. As in Lemma 4, the logarithmic bound for that lift gives the bound with the retained coefficient and the original pullback of $H$ on the starting resolution. The latter pullback is big, so the log canonical class is big. Every non-good $Y'$ must therefore lie in a smaller component processed by this finite dimension descent. Conversely every recorded component is non-good. These two inclusions identify the reduced output with $E(X,D)$. If $X_k$ is good, the output is proper and the minimum of all retained coefficients gives $b$ in Theorem 1. The argument applies over every algebraically closed extension; non-bigness of a recorded component also persists by base change of sections.

The output is intrinsically Galois-stable. It descends effectively: for example form the reduced homogeneous ideal over a finite extension and take its unique reduced Gröbner basis with a fixed term order, whose coefficients are invariant. This proves Theorem 1(1).

## 6. Arithmetic consequences

Assume now $K$ a number field and take a rational $0<c<\tau$. Work over $K$ throughout a second dimension descent, starting with $X$. For each integral positive-dimensional $K$-subvariety $W$ not contained in $E$, take a projective resolution $f:T\to W$ over $K$ with $\Delta=(f^{-1}D)_{\rm red}$ geometrically SNC. Set $P=K_T+\Delta$. Each geometric component meets the inverse image of the complement of $E$ by conjugacy. On each, $P-c f^*H$ is big: take a larger slope giving a pseudoeffective difference and add a positive multiple of the big pullback of $H$. Hence for an integer $m$ clearing the denominator,

$$
A=m(P-c f^*H)
$$

is big over $K$. Supply a generating-tuple difference for $P$ and the compatible presentation for $A$ using tensor powers of the two presentations for $P$ and $f^*H$ with signs as in the formula. Segre products give the exact identity $h_A=m h_P-mc\,h_H\circ f$.

Use [V, Theorem A] on $(T,\Delta)$ with tolerance $1/m$, this $A$, and degree $r$; it does not require geometric integrality. On the isomorphism open the lift and original point have the same field $F$. Enlarge the excluded set for this application by the finitely many places needed to spread the projective models, morphism and inclusion of the boundary in the inverse image of $D$. This can be done by clearing denominators in finite chart identities. A counted contact upstairs then yields one downstairs, so its truncated count is at most the original count with exclusions $\Sigma$. The two terms in $h_P$ cancel, giving exactly the asserted bound with the computed constant off a proper closed subset of $W$. Repeat on the image of the arithmetic exceptional set and the non-isomorphism locus, omitting pieces inside $E$. These sets are proper by dimension. Zero-dimensional pieces have computable heights; take any integral upper bound for $c h_H$ there. The maximum of the finitely many constants proves Theorem 1(2). Theorem 1(3) follows from Theorem 5 below.

## 7. Listing points over finitely generated fields and rings

**Theorem 5.** Let $K$ be a presented finitely generated field of characteristic zero, let $X/K$ be geometrically integral projective, $D\subsetneq X$ closed and $(X,D)$ of log general type. Take $U=X\setminus E(X,D)$. Given a presented finitely generated extension $L/K$, one can compute the following:

1. if $D=\varnothing$, the complete list $U(L)$;
2. for any given finitely generated $\mathbf Z$-subalgebra $R\subset L$ with fraction field $L$ and separated finite type $R$-scheme $\mathcal U$ with specified identification $\mathcal U_L\simeq(X\setminus D)_L$, all sections in $\mathcal U(R)$ whose generic point belongs to $U(L)$.

The inputs include finite presentations, the relevant field maps, equations and gluing maps. In (2) it is essential that the section be defined over all of $\operatorname{Spec}R$. There is no uniform finite list as $L$ or $R$ varies.

**Proof.** Replace $K$ by $L$ using formation of the geometric locus under extension. Write $L=k(B)$ where $k$ is a number field and $B/k$ smooth projective geometrically integral; here $k$ denotes the number field, not the algebraic closure used in Sections 1–5. In (1) call all rational points eligible. In (2) call an $L$-point eligible if it extends to the given model. We give a finite test of eligibility below. Dimension zero is elementary.

If $\dim B=0$, apply Theorem 1(2) directly over $L$ with $r=1$ and slope half the computed lower bound. For case (2) the map $R\to L$ takes values in a computable ring of $S$-integers. After enlarging $S$, the identification of the generic open spreads over that ring; eligible points then have truncated count zero outside $S$. In (1) the boundary is empty. Thus all required points have computably bounded height and can be enumerated by effective Northcott (enumerate bounded-degree minimal polynomials for the coordinate ratios).

Suppose now $b=\dim B>0$. We process geometrically integral closed $L$-subvarieties $W\subset X_L$ meeting $U$, starting with $X_L$. If $\dim W=0$, list and filter its rational points. Otherwise $W$ is of log general type relative to $D\cap W$ by definition of the geometric open. The aim of one step is a proper closed $L$-subset $Z_0\subsetneq W$ and a finite computable list containing every eligible point of $W$ outside it. Throughout the recursion eligibility refers to the *original* model.

The vertical adjustment and exceptional-image avoidance are from [V, lines 7629–7727]. That argument uses one high-degree point of a curve. Here we use finitely many low-degree points spanning spaces of sections on an arbitrary-dimensional base. The bounded-degree representation below is as in [F, §5].

### 7.1. The total space

Fix projective embeddings of $B$ with bundle $J$ and of $X$ in $\mathbf P^N_L$. Let $Z\subset B\times\mathbf P^N_k$ be the closure of $W$, with projection $\pi:Z\to B$, and $D_Z^0$ the closure of $D\cap W$. The total space is geometrically integral by geometric integrality of the base and generic fiber. Write $H$ for the Segre hyperplane class.

Choose a nonempty principal open $B_0=(G_0\ne0)$ in the fixed embedding. In case (2), shrink it so that the generators of $R$ are regular there, giving a morphism to $\operatorname{Spec}R$, and the identification spreads to an isomorphism between the base change of $\mathcal U$ and the complement of the closure of $D$ in the family for $X$ over $B_0$. Require the boundary for $W$ there to be its intersection with that for $X$, as reduced supports. These conditions hold after an effective shrinking by finite presentation and clearing denominators. Consequently any eligible point of $W$ gives a section over $B_0$ in this open of $Z$: the section factors through the closed family for $W$ by density of the generic point. In case (1), $D_Z^0$ is empty; the graph of an arbitrary point need only be rational over $B$.

There is a computable homogeneous $G$ divisible by $G_0$, nonzero on the generic point of $B$, for which the pair

$$
 (Z,D_Z),\qquad D_Z=D_Z^0\cup\pi^{-1}\{G=0\}
 \tag{4}
$$

is of log general type. To see this, resolve the total space and the inverse image of $D_Z^0\cup\pi^{-1}\{G_0=0\}$, obtaining $Y$ with reduced SNC boundary $\Delta$, and denote its map to $B$ by $p$. The restriction of $K_Y+\Delta$ to the generic fiber is big by the hypothesis on $W$ and generic smoothness. For a very ample $A$ on $Y$, some $m(K_Y+\Delta)-A$ has a nonzero section on the generic fiber. Twisting by $m q p^*J$ gives a nonzero global section for all large $q$ by the projection formula and Serre generation for the nonzero direct image. The section and integers can be found by search. Choose a general degree-$q$ form $G_1$ so that $p^*\{G_1=0\}$ is reduced and transverse to the boundary, with no shared component, by Bertini on the finitely many smooth strata (avoiding zero-dimensional images). The field is infinite. Then $G=G_0G_1$ works: the reduced inverse boundary is $\Delta+p^*\{G_1=0\}$ and has big log adjoint. This is the vertical adjustment of [V] on a higher-dimensional base.

Compute $E_Z=E(Z,D_Z)$ and a uniform slope $\beta>0$ for $H$ by Theorem 1(1). Put $Z_0=E_Z\times_B\operatorname{Spec}L$ in the generic fiber of $Z\to B$. It is a proper closed subset of $W$.

### 7.2. Degree bound for graphs

An eligible $x\in W(L)\setminus Z_0$ gives a rational section $s:B\dashrightarrow Z$ whose image is not contained in $E_Z$. It is regular away from codimension at least two by properness and normality of $B$. On its regular locus pull back the second hyperplane class to obtain $L_s$, extending uniquely to $B$ by smoothness. The coordinate sections extend by normality. Take a general complete intersection curve $\Gamma$ of $b-1$ members of $|J|$ over $k$ (for $b=1$, take $B$), smooth geometrically integral, avoiding the indeterminacy and meeting the open where $s$ avoids $E_Z$. Its genus $g$ is fixed and computable by adjunction. The restriction $s|_\Gamma$ is a closed immersion as a section over $\Gamma$. The inverse boundary on $\Gamma$ lies over zeros of $G$: in (2) by eligibility over $B_0$, in (1) because the boundary is entirely vertical. There are at most $c J^b$ geometric points there, where $c=\deg G$. Thus by Theorem 1(1) applied to this curve,

$$
 \beta\bigl(J^b+J^{b-1}\cdot L_s\bigr)
 \le 2g-2+cJ^b .
 \tag{5}
$$

Choose an integer $n\ge0$ bounding $e_s=J^{b-1}\cdot L_s$ by (5). A nonzero coordinate section has zero divisor $A_s$ of degree $e_s$. For a finite linear projection $B\to\mathbf P^b$ its pushforward is a hypersurface divisor of degree $e_s$ and the pullback dominates $A_s$ (every component occurs with at least its old multiplicity by the residue degree and ramification formulas). If $A_s=0$, take the constant form. Pad by a power of a nonzero linear form to degree $n$. Dividing by the chosen coordinate gives a nonzero section of $nJ-L_s$. Multiplying the coordinates by it represents $s$ by a nonzero tuple $F$ in $H^0(B,nJ)^{N+1}$ over $k$, possibly with common zeros.

### 7.3. Interpolation

Let $P_j$ be finitely many bihomogeneous equations cutting out $E_Z$ on $Z$, of bidegrees $(a_j,d_j)$. A unit equation can be used if the locus is empty. Set

$$
 q_{\max}=3n+\max_j(a_j+n d_j).
$$

Find a finite set $\Omega$ of closed points of $(G\ne0)\subset B$ with $[k(u):k]\le J^b$ for which evaluation over $k$ on $H^0(B,\ell J)$ is jointly injective for every $0\le\ell\le q_{\max}$. Indeed the fibers of a finite linear projection over $k$-rational points away from the image of the bad locus supply a dense set of such closed points (one may also omit the branch locus). Enumerate these fibers and stop when the finitely many evaluation matrices have full rank, using any trivializations at the points. Density and finite dimension ensure termination.

For each $u\in\Omega$ compute a finite list of possible values $s(u)$ outside $E_Z$ when the tuple does not vanish there. In case (1), every $k(u)$-point in the fiber over $u$ misses the vertical boundary modulo all but a fixed computable finite set of places. In (2), specialization gives $R\to k(u)$ and this map lands in $\mathcal O_{k(u),S_u}$ for a computable finite $S_u$. Enlarge this set so that the generic morphism from $\mathcal U_{k(u)}$ into the open of the family for $X$ above $u$ spreads, the closed fiber for $W$ and the corresponding boundary supports are compatible, and the model of (4) agrees there. Clear denominators of the finitely many maps, support relations and gluing identities to do so. The point extends by base change of the original section. Its image factors through the closed fiber for $W$ by density and misses $D_Z$ at every nonexcluded place. In both cases the only primes to be omitted depend on the data and $u$, not on $s$. The same assertion for any chosen tuple with $F(u)\ne0$ follows from separatedness on the common domain of the tuple and the section. Theorem 1(2) on $(Z,D_Z)$ over the number field $k(u)$, with $r=1$ and slope $\beta/2$, bounds the Segre height of all such values outside $E_Z$ since the count is zero. Effective Northcott gives the required finite list.

Enumerate for each $u\in\Omega$ either a skip or a member of its finite list. For a non-skipped point impose on a tuple $F'\in H^0(B,nJ)^{N+1}$ the homogeneous linear equations saying its value is proportional to the assigned second coordinate, *allowing zero*. Expand these equations over $k$. If the kernel is nonzero take just one nonzero member; retain its rational value if it passes the equations and required open conditions.

Why is one member enough? For a true tuple $F$ choose the assignment that skips exactly the points where $F$ vanishes or its value lies in $E_Z$, using the actual value elsewhere. The kernel contains $F$. Choose an index $i$ with $F_i\not\equiv0$ and one $j$ with $P_j(\,\cdot\,,F)\not\equiv0$, which exists since the generic point avoids $Z_0$. For any kernel member $F'$ and any $a,b'$ the section

$$
 F_i\,P_j(\,\cdot\,,F)\,(F_a F'_{b'}-F_{b'}F'_a)
 \tag{6}
$$

has degree $3n+a_j+n d_j\le q_{\max}$ and vanishes on all of $\Omega$. At a skip one of the first two factors vanishes; elsewhere the linear constraints kill the minor. Hence (6) is identically zero. The base is integral, so every minor vanishes identically. All nonzero kernel members give the same rational section. Thus the finite list includes every eligible point outside $Z_0$.

### 7.4. Descent and the global extension test

Recurse on $Z_0$ in strictly smaller dimension. For a geometric component not defined over $L$, an $L$-point on it is in the intersection of all its conjugates; repeat on those smaller intersections. Omit pieces inside $E(X,D)$ and keep the original model and open conditions at every step. This gives finitely many candidates and proves (1) after filtering.

For (2) cover $\mathcal U$ by finitely many affine charts $\operatorname{Spec}(R[t_{i1},\ldots,t_{i m_i}]/I_i)$. For a candidate generic point use the charts containing it. If its coordinates in a chart are $\alpha_{ij}\in L$, compute the denominator ideals

$$
 J_{ij}=\{r\in R:r\alpha_{ij}\in R\}.
$$

One can find a representation $\alpha=a/b$ over $R$ by enumeration since $L=\operatorname{Frac}R$. The denominator ideal is the colon ideal $(b):(a)$, computable by syzygies over a finitely presented $\mathbf Z$-algebra. The largest base open on which the candidate extends to that affine chart is $D(\prod_j J_{ij})$: membership in the local ring is exactly the indicated denominator condition, and the relations hold by density. These opens cover $\operatorname{Spec}R$ exactly when the sum of the product ideals is the unit ideal. The extensions coincide on overlaps by separatedness, and conversely any global extension is locally in one of the charts containing its generic point. This gives an exact test and the unique section when it exists. $\square$

## AI Usage

OpenAI Dot developed the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

[V] OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, 11 December 2026. [Arithmetic input, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L223-L287); [definitions and the distinction from effectiveness](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L370-L460); [simplex moments](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L6587-L6630); [geometric proof used in Lemmas 3 and 4](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L6753-L7528); [vertical adjustment and specialization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L7629-L7727).

[W] OpenAI, *The abc conjecture*, 11 December 2026. [Projection of points of high index, including the multivariate recursion](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1256-L1370).

[M] OpenAI, *Minimal models and Mori fibre spaces for generalized log canonical $\mathbf Q$-pairs*, 24 September 2026. [Ordinary log canonical pairs and the scope of the nef conclusion](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Minimal-models-and-Mori-fibre-spaces-for-generalized-log-canonical-Q-pairs-September-24-2026/build/sections/01-introduction.tex#L16-L77).

[A] OpenAI, *Log abundance in characteristic zero*, 24 September 2026. [Log abundance, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Log-abundance-in-characteristic-zero-September-24-2026/build/sections/introduction.tex#L11-L16).

[BDPP] S. Boucksom, J.-P. Demailly, M. Păun and T. Peternell, [The pseudo-effective cone of a compact Kähler manifold and varieties of negative Kodaira dimension](https://arxiv.org/pdf/math/0405285#page=6), Theorems 2.2 and 2.4.

[F] A. Kravatskiy, [Effective weak Bombieri–Lang over finitely generated fields](https://opensmallproblems.github.io/notes/effective-weak-lang-fg/), §5.
