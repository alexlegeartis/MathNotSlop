# An effective Bugeaud–Corvaja–Zannier gcd bound (2002)

Alexey Kravatskiy · 16 December 2026  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

For a fixed number field and a fixed finite set of places, we give an effective greatest-common-divisor height bound for every multiplicatively independent pair of $S$-units. In particular, for multiplicatively independent integers $a,b\ge 2$ and any rational $\delta>0$, one can compute an index after which $\log\gcd(a^n-1,b^n-1)\le\delta n$ for every $n$. We apply the effective Vojta inequality to Silverman's blow-up of the two-dimensional torus compactification, then control the computed exceptional curves using their normalizations. A separate, elementary exceptional-set argument suffices for the original integer sequences.

## 1. The bound and its effectivity

For multiplicatively independent integers $a,b\ge2$, [Bugeaud, Corvaja and Zannier](https://link.springer.com/article/10.1007/s00209-002-0449-z) proved that $\log\gcd(a^n-1,b^n-1)=o(n)$. Their paper appeared online in November 2002 and in *Mathematische Zeitschrift* in January 2003. Computability of the last exceptional index is not part of that conclusion. [Fuchs, Theorem 9](https://math.colgate.edu/~integers/a8nta2004/a8nta2004.pdf#page=16) gives, under its hypotheses, a computable threshold with a bounded number of unlocated further exceptions. [Murty and Murty, §§3–4](https://doi.org/10.4169/amer.math.monthly.118.07.644) record the ineffectivity of the original bound in their 2011 application to Ruderman's problem. We give a computable last-index bound and treat the number-field, $S$-unit formulation of [Corvaja and Zannier, Corollary 1](https://arxiv.org/abs/math/0311030v2).

Let $M_K$ denote the places of a number field $K$, with absolute values extending those of $\mathbb Q$. Write $n_w=[K_w:\mathbb Q_{w_0}]/[K:\mathbb Q]$ for $w\in M_K$, where $w_0$ is the place below $w$. Heights are absolute logarithmic heights. For $u,v\in K^\times$ not both equal to $1$, define
$$
G_K(u,v)=-\sum_{w\in M_K} n_w\,\log^-\max\{|u-1|_w,|v-1|_w\},
\qquad \log^-t=\min\{0,\log t\}.
$$

**Theorem 1.** Let $S$ be a finite set of places of $K$ containing its archimedean places. For each rational $\eta>0$ one can compute $C=C(K,S,\eta)\ge0$ with
$$
G_K(u,v)\le\eta\bigl(h(u)+h(v)\bigr)+C
\qquad \bigl(u,v\in\mathcal O_{K,S}^{\times},\
u,v\text{ multiplicatively independent}\bigr).
$$

**Corollary 2.** Given multiplicatively independent integers $a,b\ge2$ and a rational $\delta>0$, one can compute $N$ such that
$$
\log\gcd(a^n-1,b^n-1)\le\delta n\qquad (n\ge N).
$$

The sum in Theorem 1 includes the places in $S$. For rational $\varepsilon>0$, taking $\eta=\varepsilon/4$ also gives a computable height threshold above which $G_K(u,v)<\varepsilon\max\{h(u),h(v)\}$ for every independent pair. We do not estimate the efficiency of these computations.

## 2. The blow-up and the height

We use [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Theorem A (11 December 2026, pinned source)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L269). For a given smooth proper integral variety $X$ over a number field $K$, a reduced geometric normal-crossings divisor $D$, a big line bundle $A$, model and height-presentation data, and rational $\eta>0$, it computes equations for a proper closed subset $Z$ containing $D$ and an additive constant $C_0$ such that
$$
h_{K_X+D}(P)\le d(K)+N^{(1)}_S(D,P)+\eta h_A(P)+C_0
\qquad (P\in X(K)\setminus Z).
\tag{1}
$$
This is the degree-one case. Here $d(K)=\log|\operatorname{Disc}(K)|/[K:\mathbb Q]$, and the truncated count is zero for points integral away from $D$ outside $S$.

Put $V=\mathbb P^1_K\times\mathbb P^1_K$, and let $D_0=V\setminus\mathbb G_m^2$ be the reduced toric boundary. Let $\pi:X\to V$ blow up $(1,1)$, with exceptional divisor $E$, and take $D=\pi^*D_0$. Then $K_X+D\sim E$, and $H=\pi^*\mathcal O(1,1)$ is big. Use the same blow-up and boundary over $\mathcal O_{K,S}$. The center is disjoint from the boundary over every residue field. Each $S$-unit pair different from $(1,1)$ has a lift off $E$ over $K$; by properness the lift extends over each valuation ring outside $S$, and its reduction avoids $D$ because its projected reduction lies in the torus. Thus the count in (1) vanishes.

**Lemma 3.** There are specified height presentations with $h_H(u,v)=h(u)+h(v)$ and
$$
|h_E(P)-G_K(u,v)|\le\log4
$$
for the lift $P$ of any $(u,v)\in\mathbb G_m^2(K)\setminus\{(1,1)\}$. For positive integers $u,v\ge2$ the same presentation satisfies
$$
h_E(P)=\log\gcd(u-1,v-1)+\log\frac{uv}{(u-1)(v-1)}.
$$

*Proof.* Use the four Segre sections for $H$. For $H-E$ use the lifts of
$$
(X_1-X_0)Y_0,\quad X_0(Y_1-Y_0),\quad (X_1-X_0)(Y_1-Y_0).
$$
Their only base point on $V$ is $(1,1)$, and near that point the first two generate its ideal. After removing $E$ from the pullback, the three sections generate $H-E$. Take the difference of the two projective heights as $h_E$.

At a place $w$ put $a_w=|u-1|_w$ and $b_w=|v-1|_w$. The local difference is
$$
\log\big(\max(1,|u|_w)\max(1,|v|_w)\big)-\log\max(a_w,b_w,a_wb_w).
$$
Replacing $|u|_w,|v|_w$ in the first term by $a_w,b_w$ makes this difference exactly $-\log^-\max(a_w,b_w)$. The replacement is exact at finite places by ultrametricity and costs at most $\log4$ at each infinite place, by the triangle inequality in both directions. The normalized infinite weights sum to $1$. On positive integers the finite parts sum to $\log\gcd(u-1,v-1)$, and at infinity the displayed expression gives the claimed correction. $\square$

Apply (1) with $A=H$, using the presentation in Lemma 3 for the isomorphic bundle $K_X+D$. Outside $Z$ this gives the asserted inequality with $C=C_0+d(K)+\log4$. Replacing it by a rational upper bound is effective. The image $W=\pi(Z)$ is closed and proper in $V$, of dimension at most one. Its equations can be computed by elimination on the projective graph of $\pi$. Only $W\cap\mathbb G_m^2$ remains.

## 3. Removing the exceptional set

### 3.1. The fixed integer orbit

For this corollary take $K=\mathbb Q$ and include in $S$ the primes dividing $ab$. Choose a nonzero Laurent polynomial vanishing on $W\cap\mathbb G_m^2$ (or $1$ if the intersection is empty), and clear denominators and monomials to obtain a nonzero polynomial $R\in\mathbb Z[x,y]$. In $R(a^n,b^n)$ distinct monomials have distinct positive integer bases $a^ib^j$, by multiplicative independence. If the largest base is $B$ with coefficient $c\ne0$, let $B'<B$ be the next base and let $M$ be the sum of the remaining absolute coefficients. As soon as $|c|(B/B')^n>M$, the largest term dominates, so the point is outside $W$. The threshold can be found with rational arithmetic and is permanent; if there is only one term there is no threshold to check. Choose rational $\eta$ such that $\eta(\log a+\log b)<\delta/2$, using rational upper bounds for the logarithms. Lemma 3 and (1), after absorbing the constant into $N$, prove Corollary 2.

### 3.2. All $S$-units

Compute the geometric components of $W\cap\mathbb G_m^2$ over a finite splitting extension $L/K$. Absolute heights and $G_K$ do not change on extending the field, by the local degree formula. Isolated points and the singular points of each curve form finite computable sets and can contribute at most a computable constant; omit $(1,1)$. It remains to bound the height on the smooth loci of the curves.

For one such component $C_0$, let $C$ be the smooth projective normalization of its closure in $V_L$, and let $\nu:C\to V_L$ be the induced map. Let $B$ be the reduced inverse image of $D_0$. Original points in the smooth locus of $C_0$ lift to $C(L)$. Enlarge the places above $S$ to a fixed, computable set $S'$ so that the model, normalization map and boundary data spread out. For the contact model of $B$ use the schematically pulled-back boundary, whose generic support is $B$. The extensions over the valuation rings exist by properness and their images reduce into the torus outside $S'$. Thus their truncated count for $B$ vanishes. The coordinate functions $x,y$ on $C$ have all their zeros and poles in $B$.

Suppose $2g(C)-2+\#B(\overline L)>0$. The line bundle $M=K_C+B$ is then ample. Apply (1) over $L$ to $(C,B)$, using $A=M$ and $\eta=1/2$ and the same finite presentation for both occurrences of $M$. Off a computable finite closed subset of $C$ this gives the upper bound $h_M\le2(d(L)+C_1)$.

For completeness, this gives an effective projective height bound, not just a choice of an unspecified comparison constant. Take $m$ with $mM$ very ample and $(m-1)M$ globally generated, and present $M=mM-(m-1)M$ by computed generating tuples $s,t$. Then $m h_M-h_s=(m-1)h_s-m h_t$. This is a difference of projective heights of two generating tuples of $m(m-1)M$, using monomials of degrees $m-1$ and $m$, respectively. For two generating tuples of the same line bundle, use their joint projective image with coordinates $z_j$. Since the first subtuple, say $(u_i)$, has no common zero on that image, homogeneous Nullstellensatz certificates $z_j^N=\sum_i u_iQ_{ij}(z)$ modulo its homogeneous ideal can be found by linear algebra in successively higher degrees. Do this for both subtuples. At all places these identities bound the ratio of the two tuple sup norms in both directions, with coefficient bounds trivial away from finitely many places. This computes a bound for $h_s$.

Points in a fixed number field of bounded projective height can be enumerated: bound the absolute heights of the coordinate ratios in each chart, then enumerate their bounded-degree minimal polynomials with bounded integral coefficients. This and solving for the finite closed exceptional subset give a finite computable superset of the original points in this branch. Their $G_K$ values have a computable upper bound.

Now suppose $2g(C)-2+\#B(\overline L)\le0$. If $B$ were empty, $x,y$ would be constant, impossible for a curve mapping birationally onto its image. Hence $C$ has genus zero and at most two geometric punctures. With at most one puncture the divisors of $x,y$ would both be zero, since they have degree zero, again impossible. With two punctures $P,Q$, after a finite splitting extension we have
$$
\operatorname{div}(x)=a(P-Q),\qquad\operatorname{div}(y)=b(P-Q)
$$
for computable integers $a,b$, not both zero. Choose a primitive nonzero $(r,s)$ orthogonal to $(a,b)$. Then $x^r y^s=c$ is constant and computable. This is a translate of a one-dimensional subtorus containing the original component. If $c=1$ there are no independent pairs on it.

If $c\ne1$, set $q_w=\max(|u-1|_w,|v-1|_w)$. At a finite place with $q_w<1$ both $u$ and $v$ are units; multiplying and inverting elements within distance $q_w$ of $1$ gives $|c-1|_w\le q_w$. At an infinite place with $q_w\ge1/2$, the contribution is at most $\log2$. For $q_w<1/2$, on the disk of radius $1/2$ centered at $1$ the derivatives of the integer powers give
$$
|c-1|_w\le (|r|+|s|)2^{|r|+|s|+1}q_w.
$$
This includes negative exponents because all arguments stay away from zero. Summing and using the product formula gives the computable bound
$$
G_K(u,v)\le h(c-1)+\log\max\{2,(|r|+|s|)2^{|r|+|s|+1}\}.
$$
Taking the maximum over the finite list of bounds and the constant from (1) proves Theorem 1.

## 4. Related work

The qualitative $S$-unit estimate is due to [Corvaja and Zannier, Corollary 1 and (1.3)](https://arxiv.org/pdf/math/0311030v2#page=2). Its acknowledgments credit Silverman with deriving it from Vojta's conjecture on the blow-up of $\mathbb P^1\times\mathbb P^1$ at a point; see [Silverman (2005)](https://arxiv.org/abs/math/0407415) for the general geometric interpretation. [Levin (2019)](https://doi.org/10.1007/s00222-018-0831-z) proves broader qualitative gcd estimates on tori. Our contribution is effectivity for the stated two-dimensional case, using the computed exceptional set of Theorem A.

[Fuchs (2005), Theorem 9](https://math.colgate.edu/~integers/a8nta2004/a8nta2004.pdf#page=16) controls the number of unlocated exceptions in his setting. [Noubissie (2026), Theorem 9 and Remark 3](https://arxiv.org/html/2611.11341v1#S1.SS2) gives explicit bounds on the degree and number of exceptional hypersurfaces and on the *number* of indices violating the original integer estimate. Neither of those cited statements bounds the last exceptional index. [Goel (2026)](https://hexagonmath.org/2612.01095v1) proves an effective elliptic analogue. An effective cutoff for this gcd inequality does not give the full list of solutions to Ruderman's problem and does not establish the [Ailon–Rudnick](https://doi.org/10.4064/aa113-1-3) minimum-gcd conjecture.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the reduction and drafted this note. A separate OpenAI Dot review checked the proof and the hypotheses of the pinned Vojta theorem.
