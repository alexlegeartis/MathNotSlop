# Primitive prime ideals in shifted elliptic denominators

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Let $P,Q$ be points of an elliptic curve over a number field, with $P$ of infinite order and $nP+Q$ nonzero for every positive integer $n$. We prove the expectation of Everest and Shparlinski that each sufficiently late denominator of $x(nP+Q)$ has a prime ideal absent from all earlier positive terms. The prime can be taken to have exponent two in that denominator, and the exceptions are computable. For independent $P,Q$ the new primes with this exponent account for asymptotically the entire logarithmic norm. The main step replaces each coincidence of two indices by a short basis of a congruence lattice, then bounds the exceptional bases by the divisors of finitely many quadratic polynomials. We also identify exactly when comparing against both positive and negative indices prevents primitivity. The proof uses the effective truncated Vojta inequality in OpenAI's preprint.

## 1. Two conventions for primitive divisors

Let $K$ be a number field of degree $d$, and let $E/K$ have a fixed integral Weierstrass equation. Write $O$ for the origin. For $T\in E(K)\setminus\{O\}$ define the ideal $D(T)$ by
$$
 v_{\mathfrak p}D(T)=\tfrac12\max\{0,-v_{\mathfrak p}x(T)\}.
$$
Here $v_{\mathfrak p}$ is the additive valuation with value group $\mathbb Z$, and $v_{\mathfrak p}(0)=+\infty$. Thus the denominator ideal of $x(T)$ is $D(T)^2$; we check integrality below. Fix $P,Q\in E(K)$ with $P$ of infinite order, and put
$$
 L_n=nP+Q,\qquad D_n=D(L_n),\qquad \beta_n=D_n^2
$$
when $L_n\ne O$. Fix any finite set $S$ of places containing the archimedean places and the primes of bad reduction of the equation. A prime ideal dividing $D_n$ is **primitive at a positive index** $n$ if it divides no $D_m$ with $1\le m<n$.

**Theorem 1.** Suppose $L_n\ne O$ for all $n\ge1$. For every sufficiently large $n$, there is a primitive prime ideal $\mathfrak p\notin S$ with $v_{\mathfrak p}D_n=1$, or equivalently $v_{\mathfrak p}\beta_n=2$. The complete finite list of indices failing this conclusion is computable.

Everest and Shparlinski [1, p. 115] state the expectation of a primitive prime divisor for each sufficiently late term, for a minimal equation over $\mathbb Q$ and points over $K$. Their Theorem 1.1 bounds the number of different prime ideals in a block. Theorem 1 concerns individual terms. It does not assert arbitrarily many different primitive primes per term as suggested on p. 117 of [1], or primitivity of the rational primes dividing the ideal norms.

For the unshifted case and torsion shifts, see the historical account and theorems of Verzobio [2, Section 1]. His Theorem 1.8 treats points linked by endomorphisms and Remark 1.10 discusses the difficulty with general pairs. There is a distinction between positive indices and Definition 1.1 of [2] for the indexing ring $\mathbb Z$: the latter compares against every $m$ with $0\le |m|<|n|$, omitting $L_m=O$. Call a prime passing this test **primitive for signed indices**.

**Corollary 2.** For the signed test, allow any $Q$ and omit indices with $L_m=O$. For all sufficiently large $|n|$, $n\ne0$, there exists a prime ideal $\mathfrak p\notin S$ primitive for signed indices with $v_{\mathfrak p}D_n=1$ if and only if there is no integer $j$ with $2Q=jP$ and $nj<0$. The threshold is effective. In the excluded direction there is no primitive prime ideal at all for sufficiently large $|n|$.

For instance take $P=2R$, $Q=-R$ with $R$ of infinite order. Then $[-1]P=[2]Q$, yet for every $n\ge2$ one has $L_{1-n}=-L_n$ and $|1-n|<n$. Thus the formulation of [2, Theorem 1.8] with its signed definition requires a qualification even for integer indices. This reflection does not obstruct the positive-index expectation. We make no assertion here about other indexing rings.

### Quantitative form

Use absolute logarithmic heights and write $h=\widehat h_E$, normalized by $h(T)=\tfrac12 h_{\mathbb P^1}(x(T))+O_E(1)$. Give a finite set $\mathcal P$ of prime ideals weight
$$
 w(\mathcal P)=\frac1d\sum_{\mathfrak p\in\mathcal P}\log\mathrm N\mathfrak p.
$$
For $\mathfrak p\notin S$ put $r_{\mathfrak p}=\operatorname{ord}(\overline P)$ in the group of the reduced curve. We say $P,Q$ are independent if no nonzero integer pair $(a,b)$ makes $aP+bQ$ torsion. Otherwise take $a>0$, $b\in\mathbb Z$ coprime with
$$
 W=aQ-bP\ \text{torsion},\quad t=\operatorname{ord}(W),\quad N=an+b.
$$
We take $t=1$ for $W=O$.

**Theorem 3.** As $n$ tends to positive infinity, no nonvanishing assumption on the initial terms is needed. In the independent case, for each fixed positive integer $c$,
$$
 w\{\mathfrak p\notin S:v_{\mathfrak p}D_n=1,\ r_{\mathfrak p}>cn\}
   =h(L_n)+o(n^2).
 \tag{1}
$$
In the dependent case, for $N>0$,
$$
 w\{\mathfrak p\notin S:v_{\mathfrak p}D_n=1,\ r_{\mathfrak p}=tN\}
 =h(L_n)\prod_{\substack{\ell\mid N\\ \ell\nmid t}}(1-\ell^{-2})+o(n^2),
 \tag{2}
$$
where $\ell$ runs over rational primes. Both errors are effective: for each positive rational tolerance one can compute a threshold beyond which the absolute error is at most that tolerance times $n^2$.

Since $h(L_n)=n^2h(P)+O_{P,Q}(n)$, with $h(P)>0$, the right sides have positive quadratic lower bounds. Indeed, the product in (2) is at least $1/\zeta(2)$. The reduction of $L_n$ at a prime dividing $D_n$ is $O$, so the other indices reducing to $O$ there are precisely the integers congruent to $n$ modulo $r_{\mathfrak p}$. We draw the consequences for both conventions in Section 5.

## 2. Heights of individual and simultaneous contacts

We use Theorem A in the preprint [3], only for rational points over a fixed number field $F$. For smooth projective integral $X/F$, a reduced divisor $B$ with geometric normal crossings (possibly empty), a big line bundle $A$ and rational $\epsilon>0$, it gives
$$
 h_{K_X+B}\le N^{(1)}_S(B)+\epsilon h_A+C
 \tag{3}
$$
outside a computable proper closed set. The constant absorbs the fixed field discriminant. At good finite places the truncated term counts each reduction into $B$ once with normalized logarithmic weight. We specify projective heights by generating sections or differences of such presentations, using the maximum norm. One may enlarge $S$ by computable finite sets to spread out the data; differences in truncated terms from such changes are bounded effectively. All subsequent uses of (3) include its effectivity.

### A single point

Write $T=(x,y)$ and let $h_{\rm pl}$ be the ordinary projective height of $(y:x:1)$; the origin has coordinates $(1:0:0)$. If $v_{\mathfrak p}(x)\ge0$ then $y$ is integral by the monic equation. If $v_{\mathfrak p}(x)=-s<0$ then the right side of
$$
 y^2+(a_1x+a_3)y=x^3+a_2x^2+a_4x+a_6
$$
has valuation $-3s$. The left side cannot have that valuation if $v_{\mathfrak p}(y)\ge-s$; otherwise $y^2$ strictly dominates. Thus $s=2u$ and $v_{\mathfrak p}(y)=-3u$. In the chart $(1:x/y:1/y)$ the last two coordinates have valuations $u,3u$. In particular $v_{\mathfrak p}D(T)=u$ measures a single order of contact, and
$$
 \frac1d\log\mathrm N D(T)\le\tfrac12 h_{\mathbb P^1}(x),\qquad
 h_{\rm pl}(T)=\tfrac32 h_{\mathbb P^1}(x)+O_E(1).
$$
At the archimedean places the second comparison follows directly from the quadratic equation: for large $|x|$ the two roots divided by $|x|^{3/2}$ are bounded above and away from zero, and for bounded $|x|$ both are bounded. The constants are computable.

The presentations for the plane embedding and the $x$-map correspond to $3[O]$ and $2[O]$. Their height difference presents $[O]$ and equals $h(T)+O_E(1)$. Define
$$
 R_S(T)=w\{\mathfrak p\notin S:v_{\mathfrak p}D(T)>0\}.
$$
Apply (3) with $X=E$, $B=[O]$, $A=\mathcal O_E([O])$ and $\epsilon=\eta\in(0,1)$ rational. The canonical bundle is trivial. The exceptional set is finite, so enlarging the constant for its defined $K$-points gives, uniformly for $T\ne O$,
$$
 (1-\eta)h(T)-C_\eta\le R_S(T)
 \le\frac1d\log\mathrm N D(T)\le h(T)+C_E .
 \tag{4}
$$
In particular $R_S(L_n)=h(L_n)+o(n^2)$. The total weight with multiplicity at primes outside $S$ with exponent at least two in $D_n$ is at most
$$
 2\left(\frac1d\log\mathrm N D_n-R_S(L_n)\right)=o(n^2),
 \tag{5}
$$
since $e\le2(e-1)$ for $e\ge2$. This is why we can impose exponent one without estimating formal multiplication at residue characteristics dividing $n$.

### Two points

Use the blow-up method of Silverman [4]. Goel [5, Theorem 1.3] gives an effective elliptic gcd theorem with sharp exceptional curves. We include the fixed-field estimate needed here directly from (3), to specify its normalization and how the exceptional curves enter the congruence argument.

**Lemma 4.** For each rational $\eta>0$ one can compute a finite set of primes $S_\eta$ containing the finite primes in $S$, a constant $C_\eta$ and a finite list of elliptic subgroups $H$ of $E^2$ over $\overline K$ such that for $A,B\in E(K)\setminus\{O\}$ with $(A,B)$ on none of them,
$$
 \frac1d\sum_{\mathfrak p\notin S_\eta}
 \min\{v_{\mathfrak p}D(A),v_{\mathfrak p}D(B)\}\log\mathrm N\mathfrak p
 \le\eta\big(h(A)+h(B)\big)+C_\eta .
 \tag{6}
$$

*Proof.* Blow up $E^2$ at $(O,O)$, writing $\pi:X\to E^2$ and $F$ for its exceptional divisor. Since $K_{E^2}$ is trivial and the center has codimension two, $K_X$ is linearly equivalent to $F$. Use the Segre coordinates $(X_0:\ldots:X_8)$ from the two plane embeddings, with $X_0$ the product of the first coordinates. The forms $X_1,\ldots,X_8$ generate the ideal of the center after twisting by the hyperplane bundle: in the chart $X_0\ne0$ their ratios give all the affine coordinates. On the blow-up, dropping $X_0$ therefore presents $\pi^*\mathcal O(1)(-F)$. A height of $K_X$ off $F$ is
$$
 h_{\mathbb P^8}(X_0:\cdots:X_8)-h_{\mathbb P^7}(X_1:\cdots:X_8).
$$
Every local difference is nonnegative. At a finite place where both points reduce to $O$, set their first coordinates to one. Among the remaining Segre coordinates the least valuation is exactly the smaller of the two contact orders by the calculation above. Thus the difference bounds the left side of (6) with no factor two. Apply (3) with empty boundary, big bundle $\pi^*\mathcal O(1)$ of height $h_{\rm pl}(A)+h_{\rm pl}(B)=3h(A)+3h(B)+O_E(1)$, and $\epsilon=\eta/3$. Projecting the exceptional set down gives a computable proper closed subset of $E^2$, since $\pi$ is proper and birational.

Decompose this set into geometric components over a computable finite extension. For any component missing $(O,O)$ find a homogeneous equation vanishing on the component but not at $(O,O)$. Exclude the primes below all places where the coefficients fail to be integral or its value at $(1:0:\cdots:0)$ fails to be a unit. A pair on this component then has no common contact outside the excluded primes. This also treats every translate not passing through the origin. The origin itself is not an admissible pair.

For an irreducible curve through the origin, at least one projection from its normalization to $E$ is nonconstant, so its genus is at least one. In genus one choose a point over the origin as base point. The map to $E^2$ is a homomorphism by rigidity, so its image is an elliptic subgroup. In higher genus there are effectively only finitely many relevant points. Indeed, enlarge the field of definition to contain the component, its normalization and the maps. Nonsingular $K$-points lift rationally over that fixed field; singular points are separately finite. Apply (3) on the normalization with empty boundary, $A$ the canonical bundle, $\epsilon=1/2$, and a common nonnegative height presentation for the two canonical terms (the canonical system is base-point free). By the prescribed-constant clause of [3, Theorem A] choose the additive integer so negative that even after adding the field discriminant term it is negative. All rational points then belong to the computable zero-dimensional exceptional set. Its images other than the origin are handled by the preceding separation argument. The required decompositions, normalizations and finite sets are computed by polynomial arithmetic over number fields. $\square$

## 3. Independent shifts: a lattice for each possible period

Assume $P,Q$ are independent, so
$$
 T(v)=v_1P+v_2Q,\qquad v\in\mathbb Z^2,
$$
is injective, and $T(v)$ is nontorsion for $v\ne0$. The canonical height is a quadratic form on this lattice, with $h(T(v))\ll\|v\|^2$ for the Euclidean norm. Constants may depend on $E,K,P,Q,S,c$.

For each $1\le k\le cn$ set
$$
 \mathcal L_{n,k}=\{(x,y)\in\mathbb Z^2:x-ny\equiv0\bmod k\}.
$$
It has index $k$ and contains $(n,1)$. If $\mathfrak p\notin S$ divides $D_n$ and $r_{\mathfrak p}=k$, then every $T(v)$ with $v\in\mathcal L_{n,k}$ reduces to $O$: indeed $\overline Q=-n\overline P$. We must bound the weight of the union over these $k$.

### Short vectors and bases

Fix $0<\delta<1$ rational. If a shortest nonzero vector of $\mathcal L_{n,k}$ has length at most $\delta\sqrt n$, charge all such primes to the union of the divisors of $D(T(v))$ over all nonzero $v$ in that disk. By (4), this costs at most
$$
 \sum_{0<\|v\|\le\delta\sqrt n}\big(h(T(v))+C_E\big)
 \ll \delta^4n^2+\delta^2n .
 \tag{7}
$$
The constant is independent of $\delta$; the union does not charge a short vector separately for every $k$.

Otherwise take a shortest vector $v$ of length $\lambda>\delta\sqrt n$. The $(\lfloor\sqrt k\rfloor+1)^2$ integer points in the square $[0,\lfloor\sqrt k\rfloor]^2$ give two with the same value of $x-ny$ modulo $k$, so $\lambda\le\sqrt{2k}$. The shortest vector is primitive in the lattice, hence extends to a basis $v,w$. Replacing $w$ by $w+jv$ we may make the parallel component at most $\lambda/2$ in absolute value. The perpendicular component has length $k/\lambda$. Consequently
$$
 \|v\|+\|w\|\ll\sqrt n/\delta,\qquad
 h(T(v))+h(T(w))\ll n/\delta^2 .
 \tag{8}
$$
For each such $k$ select one basis and write $M$ for the integer matrix with these rows, so $|\det M|=k$.

### Bases on exceptional elliptic curves

**Lemma 5.** Fix an elliptic subgroup $H\subset E^2$ over $\overline K$. For all sufficiently large $n$, at most $O_H(\sqrt n)$ different $k$ admit any basis of $\mathcal L_{n,k}$ with $(T(v),T(w))\in H$. The constant and the threshold are computable.

*Proof.* In the free group of integral two-by-two matrices consider the subgroup $\Lambda$ of matrices whose row images form a point on $H$. At least one projection $H\to E$ is an isogeny. Projection of $\Lambda$ onto that row is injective: an element with zero projected row has image in a finite kernel and both rows then give torsion points, forcing both to vanish. Thus the rank is at most two, also for curves with complex multiplication. A computation of the lattice is given in Section 5.

Any candidate $M$ has relatively prime entries, since its row lattice contains $(n,1)$. Rank zero yields none, and in rank one only the two signs of a generator can occur, with a single absolute determinant. In rank two let $M_1,M_2$ be a lattice basis. Write $M=uM_1+v'M_2$; the coefficients are coprime since the entries are. For $z_n=(1,-n)^{\mathsf T}$ the row congruences say
$$
 [\,M_1 z_n\ \ M_2 z_n\,]\binom{u}{v'}\equiv0\bmod k .
$$
Multiplication by the adjugate and coprimality imply
$$
 k\mid f_H(n),\qquad f_H(n)=\det[\,M_1 z_n\ \ M_2 z_n\,].
 \tag{9}
$$
This polynomial has degree at most two. If the rational span contains no invertible matrix there is no candidate. Otherwise choose an invertible $U$ and a second independent matrix $V$ in the span. If $f_H$ vanished identically, homogeneity would give $\det[\,Uz\ \ Vz\,]=0$ for every $z\in\mathbb Q^2$. Thus $U^{-1}V$ preserves every line. Testing the lines spanned by $(1,0)$, $(0,1)$ and $(1,1)$ makes it scalar, a contradiction.

Exclude the finitely many integer roots. Then $0<|f_H(n)|\ll_H n^2$ and its divisor count is $O_H(\sqrt n)$. Indeed $\tau(m)\ll m^{1/4}$ effectively: for primes $p\ge16$ one has $e+1\le2^e\le p^{e/4}$, and for the finitely many smaller primes the ratios $(e+1)p^{-e/4}$ are bounded by convergent geometric derivative sums. $\square$

### Summing simultaneous contacts

For fixed $\eta>0$ rational, exceptional primes in $S_\eta$ contribute $O_\eta(1)$ to the union. For the remaining primes and all selected bases off the curves of Lemma 4, summing (6) and (8) over at most $cn$ choices of $k$ costs
$$
 O(\eta n^2/\delta^2)+O_\eta(n).
$$
On the finitely many exceptional curves there are in total $O_\eta(\sqrt n)$ possible $k$ by Lemma 5. For each, the denominator of the first basis point alone has weight $O(n/\delta^2)$ by (4) and (8). Including (7), we get
$$
 w\{\mathfrak p\notin S:\mathfrak p\mid D_n,\ r_{\mathfrak p}\le cn\}
 \le C_1\delta^4 n^2+C_2\eta n^2/\delta^2+O_{\delta,\eta}(n^{3/2}),
 \tag{10}
$$
where $C_1,C_2$ are independent of $\delta,\eta$. Choose first $\delta$, next $\eta$, and finally the threshold on $n$. The left side is $o(n^2)$ effectively. Equations (4) and (5) now give (1).

## 4. Dependent shifts: extracting the maximal period

Now $aL_n=NP+W$ with $N=an+b>0$. Discard the finitely many additional primes where $W$ loses order, for instance by excluding residue characteristics dividing $t$. This changes the weights by $O(1)$; for this section write $S$ for the enlarged set. For a prime $\mathfrak p\notin S$ dividing $D_n$, the point $N\overline P=-\overline W$ has order $t$. Thus $r=r_{\mathfrak p}$ satisfies
$$
 \frac r{\gcd(r,N)}=t,\qquad r=tN/j,\quad j\mid N,\quad \gcd(j,t)=1,
$$
with $j=N/\gcd(r,N)$. We must isolate $j=1$.

For each $q\mid N$ prime to $t$, we have $\gcd(q,a)=1$ as well. Put
$$
 V_q=(N/q)P+[q^{-1}\bmod t]W,\qquad
 U_q=sL_n+iV_q,\qquad sq+ia=1 .
$$
Here any integer $u$ satisfying $qu\equiv1\bmod t$ acts on $W$, also when $t=1$. Since $qV_q=aL_n$, the two identities
$$
 qU_q=L_n,\qquad aU_q=V_q
 \tag{11}
$$
hold over $K$. In particular $U_q\ne O$ and $h(U_q)=h(L_n)/q^2$.

By (11) and the definition of $U_q$, its reduction is $O$ precisely when both $L_n$ and $V_q$ reduce to $O$. Given $\overline L_n=O$, the latter condition is equivalent to $r\mid tN/q$. In one direction multiply $\overline V_q$ by $t$. Conversely, $r\mid tN/q$ makes $\overline V_q$ killed by $t$, while it is already killed by $q$, and $\gcd(q,t)=1$. This uses only the finite group law, even at primes above factors of $q$. Thus among primes of $D_n$ the ones detected by $U_q$ are exactly those with $q\mid j$.

Möbius inversion now gives the exact identity
$$
 w\{\mathfrak p\notin S:\mathfrak p\mid D_n,\ r_{\mathfrak p}=tN\}
 =\sum_{\substack{q\mid N\\(q,t)=1}}\mu(q)R_S(U_q).
$$
Apply (4) to all the $U_q$ with the same $\eta$ and constant. The absolute error from replacing the radicals by the canonical heights is at most
$$
 \eta\zeta(2)h(L_n)+C'_\eta\tau(N).
$$
The main sum is $h(L_n)\prod_{\ell\mid N,\ \ell\nmid t}(1-\ell^{-2})$. Since $N=O(n)$, first taking $\eta$ small and then $n$ large gives an effective $o(n^2)$ error. Removing exponent at least two globally by (5) proves (2), completing Theorem 3.

## 5. Primitivity and computation

*Proof of Theorem 1.* In (1) take $c=1$. In (2), if $at>1$, then $tN=atn+bt\ge n$ for large $n$. If $at=1$, we have $a=t=1$, so $Q=bP$ and the hypothesis $L_m\ne O$ for all $m>0$ forces $b\ge0$. Again $tN\ge n$. In either case no $1\le m<n$ lies in the same residue class modulo the period. The positive weight supplied by Theorem 3 proves the assertion, and the effective threshold allows the finite remaining terms to be checked directly. $\square$

*Proof of Corollary 2.* For $n>0$, if $2Q=jP$ with $j<0$, the index $m=-n-j$ has $|m|<n$ for large $n$ and satisfies $L_m=-L_n\ne O$. Since negation preserves $x$, every prime repeats. Suppose now that no such $j$ exists. In (1) take $c=2$. In the dependent case $at>2$ gives $tN>2n$ eventually. For $at=2$ one has $2Q=(2b/a)P$, because $2/a=t$ kills $W$. Hence $b\ge0$ and $tN\ge2n$. For $at=1$ we again have $Q=bP$ with $b\ge0$, now because $2Q=2bP$. The only possible index in $(-n,n)$ congruent to $n$ modulo $n+b$ is $-b$, and $L_{-b}=O$ is omitted. Thus the maximal-period primes from (2) pass the signed test in every remaining case. For $n<0$ replace $P$ by $-P$ and $n$ by $-n$, which replaces $j$ by $-j$. $\square$

### Effectivity of the group computations

All estimates require only given points over explicitly computed number fields, not generators for a Mordell–Weil group. Here are details of the procedures.

The canonical height and its bilinear pairing on any finite list of points can be approximated with certified errors. On the $x$-line, doubling is a degree-four morphism. The coefficients of a pair of homogeneous defining forms and homogeneous Bézout identities for their resultant bound the difference between the image height and four times the original height, above and below. Dividing by successive powers of four and summing a geometric tail gives the canonical height with a computable error. The Néron–Tate form is positive definite on the real span modulo torsion [6]. In particular $h(P)$ has a computable positive lower bound.

To find all integral relations among $s$ given points, enumerate exact zero relations by the group law while certifying nonzero Gram minors by interval approximation. The ranks certified from below for the kernel and image eventually sum to $s$: torsion in the image can be killed by an integer and so does not change these ranks. Saturate the resulting kernel lattice to find all combinations mapping to torsion. Compute the orders of the images of its basis by repeated addition, and enumerate the finitely many residues modulo these orders to recover the exact kernel by integer linear algebra. This also decides independence and produces $a,b,W,t$ in Section 1.

For Lemma 5, suppose the first projection $\alpha:H\to E$ is an isogeny of degree $e$, with other projection $\beta:H\to E$; exchange coordinates if needed. With $\widehat\alpha$ the dual isogeny, the map
$$
 E^2\longrightarrow E,\qquad (A,B)\longmapsto [e]B-\beta\widehat\alpha(A)
$$
kills $H$ and has kernel of dimension one. Its identity component is exactly $H$. One can compute the dual by factoring $[e]$ through $\alpha$, or enumerate morphisms over number fields and check the two dual-isogeny identities. Apply the relation procedure to the images of $(P,O),(Q,O),(O,P),(O,Q)$. The resulting kernel lattice maps into finitely many components of the displayed kernel. Compute the subgroup landing in $H$ by testing its basis images modulo their orders in this finite component group: the least positive multiples landing in $H$ are found by repeated addition and membership tests. This gives precisely $\Lambda$.

Thus the exceptional constants, polynomial roots and ranks in (10) all admit finite computation. The bounds above can be used with any prescribed rational error, so, in particular, one may choose errors below a fixed fraction of $h(P)/\zeta(2)$ and find a cutoff for positivity. The algorithm asserts termination, not a practical numerical size for this cutoff.

## AI Usage

OpenAI Dot developed and checked the argument and drafted this note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. G. Everest and I. E. Shparlinski, [Prime divisors of sequences associated to elliptic curves](https://doi.org/10.1017/S0017089504002113), Glasgow Math. J. **47** (2005), 115–122.
2. M. Verzobio, [Primitive divisors of sequences associated to elliptic curves with complex multiplication](https://doi.org/10.1007/s40993-021-00267-9), Res. Number Theory **7** (2021), article 37.
3. OpenAI, [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), preprint, 11 December 2026, [Theorem A and height conventions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271).
4. J. H. Silverman, [Generalized greatest common divisors, divisibility sequences, and Vojta's conjecture for blowups](https://arxiv.org/abs/math/0407415), Monatsh. Math. **145** (2005), no. 4, 333–350.
5. D. Goel, [The elliptic Bugeaud–Corvaja–Zannier bound holds effectively](https://hexagonmath.org/pdf/2612.01095v1), Hexagon 2612.01095v1, December 2026.
6. J. H. Silverman, [Canonical heights on abelian varieties](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=25), Arizona Winter School lecture notes, 2024, Theorem 5.4.
