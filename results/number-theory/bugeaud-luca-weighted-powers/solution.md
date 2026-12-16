# Bugeaud–Luca’s question on weighted differences of powers (2006)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

## Abstract

Fix a finite set of primes $S$. We prove effective finiteness for $A(a^X-a^x)=B(b^Y-b^y)$ with positive bases $a,b>1$, $A,B,b$ supported on $S$, $\gcd(Aa,Bb)=1$, and $X>x$, $Y>y$. This simultaneously removes the primality restriction on $a$ and replaces the fixed positive $b$ by an $S$-unit in the extensions proposed by Bugeaud and Luca in 2006. The [effective Vojta inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L269) bounds points outside a computed exceptional set on a plane. We treat the exceptional curves using contact orders and an identity of Laurent polynomials. If negative bases are allowed in the proposed relaxation, an elementary family shows that finiteness is false.

## 1. Original question, exact statement, and sign conventions

In [*On Pillai’s Diophantine equation*, NYJM 12 (2006), 193–217](https://nyjm.albany.edu/j/2006/12-12.html), Yann Bugeaud and Florian Luca prove Theorem 2.1 for the weighted equation (5) with a prime, fixed b, and with positive A,B,a,x₁,x₂,y₁,y₂. Their fixed b is described as nonzero in [Theorem 2.1, p.195](https://nyjm.albany.edu/j/2006/12-12.pdf#page=3), but the motivation on [p.194](https://nyjm.albany.edu/j/2006/12-12.pdf#page=2) explicitly says they allow any fixed positive b. In [§7, p.216](https://nyjm.albany.edu/j/2006/12-12.pdf#page=24) they ask to “relax the condition ‘a is a prime’, to, say, ‘a is an integer’” or replace “‘b is fixed’ by the condition ‘b is an S-unit’”; they also ask separately for an effective version. They define their set of integer S-units with both signs, but the variable q version of their Theorem 4.2 is explicitly positive and assumes the two exponents on the a side fixed. The following result covers all exponents and both proposed relaxations for positive b.

**Theorem.** Given any finite set S of rational primes, one can compute the complete finite set of tuples of positive integers $(a,b,A,B,X,x,Y,y)$ with $a,b>1$, $A,B,b$ supported on S, $\gcd(Aa,Bb)=1$, $X>x$, and $Y>y$, satisfying
$$
 A(a^X-a^x)=B(b^Y-b^y).
 \tag{1}
$$
The unsorted formulation with unequal exponents gives the same tuples and their simultaneous reversal. In the positive-base equation $b=1$ contributes no solution with unequal $a$-exponents. The theorem asserts termination, not a practicable running time.

**Negative bases.** If the proposed relaxation to arbitrary a is read literally to allow negative b, finiteness is false, already for fixed $b=-2$ and $S=\{2\}$. For each odd $v\ge1$ take
$$
 a=2^v+1,\quad A=1,\quad B=2^{v-1},\qquad (X,x,Y,y)=(2,1,v+1,1).
$$
Here the two $b$-exponents have opposite parity. Both sides equal $2^v(2^v+1)$ and $\gcd(Aa,Bb)=1$. For odd $v>1$, $3\mid a$, so the family does not contradict the prime-$a$ hypothesis of the earlier theorem.

## 2. Two elementary effectivity preliminaries

**Integral points on a log-general-type curve.** Given a smooth projective geometrically integral curve $C$ over an explicitly presented number field $K$ and a reduced divisor D with $2g(C)-2+\#D(\overline K)>0$, Theorem A effectively bounds and enumerates all points integral on $C\setminus D$ over a fixed supplied model away from fixed bad places. Indeed, use $M=K_C+D$ of positive degree for both height bundles, relative degree one and $\eta=1/2$. The truncated count vanishes, and Theorem A gives $h_M(P)\le2(d(K)+C_0)$ off a computed finite set. To make the comparison constant effective, choose $mM$ very ample and $(m-1)M$ globally generated, present M by their computed generating tuples $s,t$, and compare $m h_M$ with $h_s$. Their difference $(m-1)h_s-mh_t$ is the difference of two projective heights from generating tuples for the same bundle, by taking the indicated monomials. In the joint projective image homogeneous Nullstellensatz certificates bound the two tuple sup norms relative to one another, with constants computable from their coefficients and zero logarithmic contribution away from a finite set. This computes a projective height bound, and then one enumerates bounded-height projective coordinates (bounded degree and coefficient bounds for the coordinate-ratio minimal polynomials) and the finite closed set. The same argument on $\mathbb P^1$ with marks $0,1,\infty$ solves the two-term S-unit equation effectively.

We use this with D the union of poles of an explicitly specified list of rational functions required to take S-integral values, plus the zeros and poles of functions required to take S-unit values. Enlarge the places once for the computed curve, functions and models. At a remaining finite prime the boundary contact follows via extension to the maps to $\mathbb P^1$ and reduction; an integral value cannot reduce to a pole and an S-unit cannot reduce to $0$ or $\infty$. For a closed rational subset of the plane we compute normalizations of the projective curve components, and treat isolated and singular points separately. If a geometric component differs from a Galois conjugate, any rational point on it lies in their finite intersection, so for the curves with further rational points we can work over $\mathbb Q$ before optional splitting of punctures. All the finite algebraic operations here can use elimination, normalization, and finite extension arithmetic.

**Fixed gap functions.** Write $f_0=a^{X-x}$, $g_0=b^{Y-y}$, and $h_0=Aa^x/(Bb^y)$, so $g_0-1=h_0(f_0-1)$. For a prescribed integer $f_0>1$, coprimality in (1) gives $Bb^y\mid f_0-1$, a finite divisor list. It also gives finitely many $a,X-x$ from $f_0=a^{X-x}$. For each such choice the displayed equation is a two-term S-unit equation in $g_0$ and $g_0-1$ after adding the finitely many factors of $a$ and the fixed coefficients. This yields finitely many computable $g_0,h_0$. Prescribing $g_0$ is symmetric: $Aa^x\mid g_0-1$, and one uses the S-unit equation in $f_0$ and $f_0-1$. Finally, any one triple $(f_0,g_0,h_0)$ recovers a finite list of original tuples: factor the power values $f_0,g_0$ to enumerate their bases and positive exponent gaps. In $h_0$ in lowest terms, its numerator is $Aa^x$ and its denominator $Bb^y$ by coprimality; these integers give a finite list of $x,y$ and determine $A,B$. Test (1) and all input conditions exactly. This also shows that any finite set of projective points from the proof below can be converted to the required finite list.

## 3. Plane bound and valuations on its exceptional curves

Let $V\subset\mathbb P^3$ be the plane $X_1-X_2=X_3-X_4$, and let $D$ be its four coordinate sections. The four lines have geometric simple normal crossings (indeed every triple of their defining linear forms is unimodular in integral plane coordinates). Thus $K_V+D\sim\mathcal O(1)$. The point of a solution is
$$
 P=[Aa^X:Aa^x:Bb^Y:Bb^y].
 \tag{2}
$$
These integer coordinates are primitive because $\gcd(Aa,Bb)=1$. Its standard height $H$ satisfies $H\ge 2\log a$. With the standard integral model and excluding S, every prime of boundary contact divides a, so $N^{(1)}_S(D,P)\le\log a\le H/2$. Apply Theorem A over $\mathbb Q$ with both height bundles $\mathcal O(1)$ and $\eta=1/4$. This computes a proper closed set Z outside which $H\le4C_0$. Enumerate those primitive projective points. Isolated points and curve singularities of Z can be enumerated algebraically. Only smooth points of its curve components away from D remain.

Fix a projective normalized curve $C$ over $\mathbb Q$ from Z. Reuse $f_0,g_0,h_0$ for these rational functions on C. If either $f_0$ or $g_0$ is constant, any valid positive integral value is covered by the fixed-gap lemma. Otherwise choose a finite enlargement $S_0$ of S that works for all the models and the finitely many geometric points of C above $[0:0:1:1]$. Such an enlargement can be made effectively after a splitting extension by making those points disjoint after reduction, extending the normalization map and computing local uniformizers and the units in the factorizations of $f_0,h_0$ at those points. To be explicit, in a Zariski neighborhood of any such point Q, one chooses a local parameter $u_Q$ and writes each nonzero function as $u_Q^e$ times a regular unit; after spreading these finite neighborhoods and units, away from finitely many places the identities hold on the entire residue tube of the corresponding section. Include the underlying rational primes of all excluded places in $S_0$.

If a is supported on $S_0$, all of $f_0,g_0,h_0$ are $S_0$-units. Otherwise choose a prime $p\notin S_0$ of a. The reduction of (2) is $[0:0:1:1]$. At a place of the splitting field above p, the point on C reduces to one of the spread points Q above this vertex by properness. Its valuations of $f_0,h_0$ are respectively $(X-x)v(a)$ and $xv(a)$. Thus $k/\ell=(X-x)/x$ is the ratio of their orders at Q. There are only finitely many computable possible positive reduced pairs $(k,\ell)$, and for that pair $f_0^\ell h_0^{-k}$ is an S-unit: outside S the valuations cancel exactly. This includes points with further factors of a in S or in $S_0$.

## 4. Curves with all three functions S-units

Use §2 with boundary the zeros and poles of $f_0,g_0,h_0$. If the pair is log general type, it gives the desired finite effective list. Otherwise a nonconstant function forces at least two punctures, and the inequality $2g-2+\#D\le0$ forces genus zero and exactly two. After splitting them our curve is $\mathbb P^1$ with a coordinate T in which the punctures are $0,\infty$; all three functions are nonzero monomials in T. The identity
$$
 1+h_0 f_0=h_0+g_0
$$
is an identity of Laurent polynomials. At a valid point all four terms are positive, so an exponent group appearing on only one side is impossible. If there is only one exponent group the functions are constant; otherwise the two groups must each pair one term from either side, and the constant term 1 forces $h_0=1$ or $g_0=1$ identically. The first would force $Aa^x=Bb^y$ despite coprimality and $a,b>1$, the second contradicts positive gap. Thus all base-supported points are effectively bounded. This argument applies with any new fixed finite set of places that arises below.

## 5. One support free: the Laurent binomial argument

For a remaining pair $(k,\ell)$ from §3, abbreviate $f=g_0$, $g=f_0$, and $h=1/h_0$. Then $f,g$ are positive integers greater than one at our points, and
$$
 g-1=h(f-1),\qquad f\ \text{and}\ g^\ell h^k\ \text{are S-units}.
 \tag{3}
$$
Take for D the union of the poles of f,g and the zeros/poles of the two prescribed S-unit functions. The log-general-type case is covered by §2. Otherwise f nonconstant implies exactly two punctures on the genus-zero curve. Split them and write $f=C T^m$ with $m\ne0$, and $g^\ell h^k=D T^e$, using nonzero constants. The function g is Laurent in T. If g is a monomial too, enlarging S by the divisors of the fixed constants gives that T, f, g and then h are S-units at all our points. Use §4. If g is not a monomial, it has a nonzero finite root. At any such root in $\overline K$, (3) implies $h$ has a pole, so $f=1$ there and $f-1$ has a simple zero. Therefore $\operatorname{ord}h=-1$ and $\ell\operatorname{ord}g=k$. Since the two exponents are coprime, $\ell=1$. All the nonzero finite zeros of g have multiplicity exactly k.

For the remaining algebra we can work on a real branch where f and g both tend to $+\infty$ at a common pole. To see that this entails no gap in the enumeration, if no such real branch exists, the minimum of f and g on their positive real locus is bounded: compactness of the normalized projective real curve would otherwise give a subsequence tending to a common pole with positive one-sided leading signs. A bound is then computable by real algebraic quantifier elimination directly on the normalization, and each of the finitely many small positive integer values of one of the functions is covered by §2. If a positive common pole branch exists, send its real pole to infinity and the other puncture, automatically real in a real two-point divisor, to zero. Orient $T>0$ near the selected branch. Then $C>0,m>0$.

Adjoin a variable $s$ with $T=s^k$ and take the positive real branch $s>0$. The zero multiplicities allow a Laurent polynomial $z(s)$ with real coefficients and $g(s^k)=z(s)^k$: remove the monomial factor of g and take the k-th root of the remaining polynomial with roots counted in conjugate pairs, extracting the real leading constant (positive if k is even). From $g h^k=D T^e$ and (3), after absorbing the chosen root of the scalar in a nonzero real constant $E$, we obtain
$$
 z^{k+1}-z=E s^e(C s^{km}-1).
 \tag{4}
$$
Here $(z h)^k=D s^{ke}$ implies $z h=E s^e$ as a rational-function identity; the real coefficient exists since $z,h$ are real. The right side is a binomial with opposite coefficient signs.

If z has poles at both zero and infinity, for odd k the even power $z^{k+1}$ gives positive leading coefficients at both ends, contradicting (4). For even k, the odd power gives opposite signs at the ends only when z tends to opposite infinities along $s>0$. Continuity then gives distinct positive preimages of $-1,0,1$ under z, three roots of (4)'s left side, whereas the right side has exactly one positive root. This is impossible. Therefore z is polynomial with positive degree n, and $e\ge0$.

If $e>0$, then $P(z(0))=0$ for $P(Z)=Z^{k+1}-Z$. All zeros of P are simple, so $\operatorname{ord}_0(z-z(0))=e\le n$. Each nonzero critical value of P comes from one simple critical point; its n preimages under z are nonzero, unramified for z, and critical for the right side of (4). Indeed all nonzero critical points of that binomial are simple, so ramification in z at such a preimage would give a critical point of order at least three. Each fixed nonzero critical value of $E s^e(C s^{km}-1)$ occurs at at most $\gcd(e,km)$ critical points: the critical $s$ differ by $km$-th roots of unity and their critical values are proportional to $s^e$. Hence $n\le\gcd(e,km)\le e$ and $z=z(0)+c s^e$. For $k>1$, the intermediate coefficient of $s^{ke}$ in $z^{k+1}-z$ forces $z(0)=0$. Then g is monomial, already covered. If $k=1$, $z(0)=0$ or 1. The first again gives a monomial; in the second, comparison of the two coefficients in (4) gives $f=1-g$, impossible for the positive pair.

If $e=0$, the binomial on the right of (4) has at most one critical value, while $P(Z)$ has k distinct critical values (its nonzero critical roots satisfy $Z^k=1/(k+1)$ and have distinct values proportional to Z). All outer critical values occur on composition with a nonconstant polynomial. Thus $k=1$ and $z=g$. Now $(g-1/2)^2=EC s^m+1/4-E$. Since a nonconstant binomial with nonzero constant term has simple roots, it cannot be a square. Thus $E=1/4$, and the identity $g h=E$ gives $g h=1/4$. In original variables $k=\ell=1$ means $X-x=x$, and hence
$$
 g h=f_0/h_0=Bb^y/A=1/4,
$$
contradicting $\gcd(A,Bb)=1$ and $b>1$.

Every exceptional branch is now bounded effectively, either directly or using §§2 and 4. The finite reconstruction at the end of §2 proves the theorem.

## Related Work

[Goel, Hexagon:2612.02411v1 (15 December 2026)](https://hexagonmath.org/2612.02411v1) studies the effective fixed-gap Pillai problem, in which two perfect powers differ by a prescribed integer. Here both sides have two powers with a common base and a coefficient, and the common difference is not prescribed.

* Y. Bugeaud and F. Luca, [*On Pillai’s Diophantine equation*](https://nyjm.albany.edu/j/2006/12-12.html), NYJM 12 (2006), 193–217. Theorem 2.1 is the fixed-b prime-a qualitative result. Theorem 4.2 treats the positive S-unit b specialization when the two a-exponents are fixed, and is qualitative. Their Theorem 6.1 derives finiteness of the unweighted variable-base problem from ordinary abc; it does not treat variable S-unit coefficients with the requested hypotheses. This proof answers their separate §7 proposed relaxations and gives effectivity.
* F. Luca, *On the diophantine equation $p^{x_1}-p^{x_2}=q^{y_1}-q^{y_2}$*, Indag. Math. 14 (2003), 207–222, covers earlier prime-base scope. [Miyazaki–Pink](https://doi.org/10.1017/S030500412510131X), *Math. Proc. Cambridge Philos. Soc.* 179 (2025), 737–784 (first preprint [29 March 2024](https://arxiv.org/abs/2403.20037v1)), Problem 1.5 and Theorem 1.7, give unweighted fixed-base qualitative finiteness and explicitly connect Corollary 1.9 to the older §7 question. Their Proposition 4.13 is a revisited special case of Theorem 4.2, with a prescribed exponent pair; see their §11.2 for effectivity discussion. Neither is the weighted extension with all exponents variable. Nothing here asserts Bennett’s exact list.
* The effective input is the dated and pinned Theorem A linked in the abstract. It computes an exceptional set and constant for the specified model and height presentations. We do not remove the coprimality condition or classify the eleven identities in Bennett’s conjecture.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the proof and drafted the note.

## AI Reviewers

A separate OpenAI Dot mathematical review checked the plane model, the valuation ratios, and the Laurent and critical-value arguments.
