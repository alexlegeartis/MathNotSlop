# Square Products of Two Disjoint Blocks of Consecutive Integers

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

## Abstract

For every fixed pair of lengths $15\le h\le L$, the product of two disjoint blocks of consecutive positive integers of these lengths is a square only finitely often, assuming the truncated Vojta inequality. The Vojta input and Siegel's theorem reduce the question to rational functions with at most two common poles. We rule these out by a local count of odd preimages. An enlargement argument for even lengths, a logarithmic derivative estimate for odd lengths, and a separate count at a common boundary circle lower the previous threshold of $35$ to $15$.

## 1. The problem

Bauer and Bennett [1, Theorems 2.1 and 2.2; p. 264] distinguish the problem with *two* blocks from an earlier proposal of Erdős and Graham about several blocks. They prove infinitude for any fixed number of at least three blocks of length four. They also give infinite two-block families when the shorter length is two or both lengths are three, and note infinitude for $(3,4)$. For two fixed lengths starting at four they predict finiteness, mentioning a private argument of P. G. Walsh supporting $(4,4)$ via $abc$.

**Theorem 1.**
Assume the truncated Vojta inequality in [4, Theorem A]. For every fixed pair of integers $15\le h\le L$, only finitely many positive integer pairs $(x,y)$ satisfy

```math
  (x+h\le y\ \text{or}\ y+L\le x),\qquad
  \prod_{i=0}^{h-1}(x+i)\prod_{j=0}^{L-1}(y+j)=z^2\quad(z\in\mathbf Z).
```

The lengths are fixed separately, with no parity restriction. We make no uniform claim as they vary and no claim here for $4\le h<15$. We use the stated external inequality without verifying it. Our use of Siegel's theorem gives finiteness, not a numerical upper bound on $x,y$.

**Guide to the proof.** Section 2 reduces an infinite family to a rational parametrization. Section 3 gives two sufficient tests for ruling one out. Sections 4–6 count marked preimages on disks; Sections 7–8 handle a circle on which the two reductions may have poles in opposite directions. Section 9 proves the tests cover all lengths: exact arithmetic for $171\,405$ pairs with $L<600$, and inequalities in two ranges for $L\ge600$. This revision includes the reductions from the earlier $h\ge35$ argument so that it can be read independently.

## 2. Reduction to rational functions

Suppose that there are infinitely many such pairs. Write $F_d(T)=\prod_{i=0}^{d-1}(T-i)$ and $X=x+h-1,\ Y=y+L-1$.

Apply [4, Theorem A] over $\mathbf Q$ with point degree one on $(\mathbf P^1)^2$ with vertical and horizontal fibers at all respective roots and infinity. Their union $\mathcal D$ has geometric simple normal crossings, and $K+\mathcal D$ has bidegree $(h-1,L-1)$. Writing $H$ for logarithmic height, the ample error height is $H(X)+H(Y)$. The resulting truncated counting function, for our integral coordinates, counts each prime meeting the boundary at most once, even at a crossing, up to a fixed bounded contribution at bad primes. It is therefore at most $\log\operatorname{rad}(F_h(X)F_L(Y))+O(1)$. Since the product is a square, we obtain

```math
 (h-1)H(X)+(L-1)H(Y)
 \le (hH(X)+LH(Y))/2+\epsilon(H(X)+H(Y))+O(1)
```

off a fixed proper closed set. Taking $\epsilon=1/4$ leaves just finitely many pairs off finitely many curves. Adjoin $z$ by the same square equation over every affine curve. Each geometrically irreducible component with infinitely many integral points is defined over $\mathbf Q$: distinct geometric components have finite intersection, so a dense set of rational points forces Galois stability. Discard the finitely many singular points and component intersections before normalizing. Siegel's theorem on integral points [5] says that the smooth projective model then has genus zero and at most two geometric points at infinity. Indeed its affine coordinates have only fixed bad primes after normalization, by integrality and clearing fixed denominators. Neither $X$ nor $Y$ can be constant: otherwise the other coordinate and $z$ give a nonconstant map to a smooth positive-genus hyperelliptic curve. The remaining model has rational points, hence is $\mathbf P^1$ over $\mathbf Q$. The points at infinity are precisely the union of the pole sets of $X,Y$, as $z$ has no other pole.

If two such points are rational, take a parameter $t$ putting them at $0$ and infinity. Both $X$ and $Y$ are Laurent polynomials over $\mathbf Q$; for each of the two poles choose a coordinate having it. Clearing denominators in the equation that this coordinate equals an integer shows that $t$ and its reciprocal have bounded denominators (apply the rational root theorem to the coordinate with pole at infinity for $t$ and at zero for its reciprocal). This gives only finitely many $t$. Hence there is one shared pole, or a Galois-conjugate pair shared by both; in the latter case the multiplicities at the two poles are equal for each function. In either case, writing $s=1$ or 2, $m=\deg X$, $n=\deg Y$, each pole has orders $m/s,n/s$. A conjugate nonreal pair is impossible: a subsequence of real rational parameters giving unbounded values must approach a real pole by compactness. Hence a conjugate pair is necessarily real.
Passing to a subsequence along one real side of a pole, we have $X,Y\to+\infty$ with the original disjointness condition.

We will rule out the existence of nonconstant rational functions $X,Y$ satisfying these common-pole conditions, $F_h(X)F_L(Y)=z^2$, and disjoint positive blocks along the stated sequence. Choose a parameter putting a sole pole at infinity or putting two poles at $0,\infty$, over a number field if necessary. Thus we have polynomials or Laurent polynomials, and we may use any embedding into $\mathbf C_p$ at a prime $p$.

## 3. Two numerical tests

**Proposition 2.**
Let $15\le h\le L$. The rational functions in Section 2 cannot exist if there is a prime $p>L+1$ for which the following choices satisfy either test.

Put $P=p-h$, $Q=p-L$, $r=(h-2)/(L-2)$. For each $d=h,L$ choose an integer $w=w_d\ge1$ with $d+w\le p$ and $2(w+1)\le d$. Define

```math
 A_d=\max\left(\frac{3d}{d-w}-2,\frac{2d}{w}-2\right),\qquad
 B_d=\max\left(\frac d{d-w},\frac d{w}\right).
```

Independently for either length we may instead set both entries equal to

```math
             K_d=\max\left(\frac{2d}{d-3},\frac d{p-d}\right),
```

or to zero when $d$ is even. Set $S=\max(A_h,B_L)$, $T=\max(A_L,B_h)$. Write $[x]_+=\max(0,x)$. For $0\le R<1$ let $C(R)$ be the maximum of

```math
\begin{aligned}
 C_1&=\frac{r+2R}{1-R}+\left[\frac1{1-R}-S\right]_+,&
 C_3&=\frac{(1+r)/2+2R}{1-R},\\
 C_2&=\frac{1+\max(2R-1,2Rr)}{1-R}+r\left[\frac1{1-R}-T\right]_+.
\end{aligned}
```

In both tests require the strict inequality

```math
                S+rT+\Lambda+A_0<h-2 .                     \tag{1}
```

**Affine test (A).** Require $p<2h-4$ and

```math
         Q+\frac{(L-h)(L-2)}{h+L-2}>1+\frac{2PQ}{p}.
```

Require also $Q\ge6,3,4$ if $L-h=0,1,2$, respectively. Set $A_0=2$ if $L=h$, $4$ if $L=h+1$, zero otherwise. With $R=P/h$ and $\eta=1-A_0/h$, put

```math
 \Lambda=\max\left(2,\ \eta C(R),\ \frac{\eta(p-1)(1+r)h}{2p(2h-p-4)}\right).
```

**Interpolation test (I).** Choose $0\le j\le h-2$ with $h+j+1\le p$. Write $\theta=Q/L$ and require

```math
 R=\max\left(\frac{j+1}h,1-\frac{j+1}h+\theta\right)<1,\qquad
 k=\max\left(1+\frac{j+1}h+\frac1L,\ 1-\frac jh+\frac pL\right)<2-\frac3h .
```

Take $A_0=0$, $\eta=1$ and

```math
 \Lambda=\max\left(2,\ C(R),\ \frac{(1/2+\theta)(1+r)}{1-R}
                           +\left[\frac{2R}{1-R}-S\right]_+\right).
```

## 4. Odd preimages and maximal disks

Call a preimage of an integer root of $F_h$ by $X$ a marked point for $X$, and likewise for $Y$. Away from the common poles, the two sets of points marked to odd order agree, since the product is square. Denote this common set by $\Omega$. Replacing a positive multiplicity $e$ by its parity loses at most $2(e-1)$. By Riemann–Hurwitz the total ramification of $X$ away from the poles is $2m-2-(m-s)\le m$, and likewise for $Y$. Hence

```math
 |\Omega|\ge\max((h-2)m,(L-2)n),\qquad
 D=\frac{|\Omega|}{h-2},\quad m\le D,\quad n\le rD.           \tag{2}
```

We will count $\Omega$ locally and obtain an upper bound strictly below $(h-2)D$.

On a closed $p$-adic disk of radius in the value group, use an affine change of variable to identify it with the unit disk. The norm is the maximum absolute value of the resulting coefficients. Then the reduction degree of a nonzero polynomial divided by a scalar of its own norm is its number of zeros on the disk with multiplicity. This follows by factoring and multiplicativity of the Gauss norm: factors with exterior roots reduce to constants after normalization. The same holds for a Laurent polynomial if the disk avoids zero with radius less than the absolute value of its center; the monomial denominator then has constant nonzero normalized reduction. In particular we can count actual characteristic-zero critical points by applying the rule to a derivative normalized by *its own* norm, even if the map has inseparable reduction.

For polynomials, around each point of $\Omega$ take the largest closed disk where both maps have norm $\le1$. Such disks exist, are disjoint or identical, and on each at least one map has nonconstant reduction. Indeed a disk norm is the product of the leading absolute coefficient and the maxima of the radius and the root distances. The last admissible radius belongs to the value group by the finite rational slopes, and a constant reduction for both maps would permit further enlargement.

For two poles, use the interval

```math
             I=\{r>0:\|X\|_r,\|Y\|_r\le1\},\qquad
             \left\|\sum a_i t^i\right\|_r=\max_i |a_i|r^i.
```

It is empty, a singleton or a compact interval by convexity and both pole orders. Around each point $z_0\in\Omega$ of modulus $r\notin I$, take the analogous largest disk of radius $R<r$. It exists because, by factoring after clearing monomial denominators, the disk norms tend to the displayed radius norms as $R\uparrow r$: $|t-a|$ has disk norm $\max(R,|z_0-a|)$, tending to $\max(r,|a|)$. The disjointness and nonconstant-reduction assertions are unchanged. The remaining circles, where $r\in I$, are handled in Section 7.

We call a map *active* on a disk or circle of simultaneous norm at most one if its reduction is nonconstant; otherwise it is passive. On a circle of radius in the value group, scale the parameter to make the radius one. Factoring after multiplication by a monomial shows that the number of zeros on this circle is the number of roots of the normalized reduction away from $0,\infty$, with multiplicities. For an ordinary polynomial of norm one the number of roots in the open disk equals the order of the reduction at zero.

## 5. Disks with one active map

### 5.1 Parity under enlargement

If the active map $f$ has even length $d$, this case is impossible. Let $g_0$ be the other map and choose a point $c\in\Omega$ in our disk, with $g_0(c)$ an integer mark. Enlarge the disk about $c$. The norm of $f$ becomes strictly greater than one, since a nonconstant term in its reduction attained the maximum. Equivalently one may factor the numerator: the active reduction has a root, so the disk norm increases strictly with the radius. For Laurent polynomials this applies while the radius is below $|c|$, since the denominator has fixed norm there.

On these disks the norm of $g_0-g_0(c)$ is continuous and initially less than one. At its first value one, $g_0$ has norm one and nonconstant reduction: the difference vanishes at the center and has nonzero reduction. For polynomials this radius always occurs. In the Laurent case the limit at radius $|c|$ is the corresponding circle norm, as in Section 4. If the limiting difference norm exceeds one it has already passed through one. Otherwise on that circle $\|g_0\|_{|c|}\le1$ and $\|f\|_{|c|}>1$. If $g_0$ is not already active there, all its nonconstant Laurent terms have norms strictly below one, including when its constant term has norm one. By convexity of $\log\|f\|_\rho$ in $\log\rho$, choose a direction toward zero or infinity in which it stays positive. Along it, the maximum norm of the *nonconstant* terms of $g_0$ is continuous and eventually exceeds one, because there are poles at both ends. At the first value one the constant term still has norm at most one, so $g_0$ is active. Each first radius can be taken in the value group by rational slopes.

On the resulting disk or circle, divide each factor of $F_d(f)$ by a scalar of norm $\|f\|>1$. All $d$ normalized factors have identical nonzero reduction. Their product and the scalar's $d$th power are squares. Reducing the original identity thus shows $F_{d'}(\bar g_0)$ is a square, where $d'$ is the other length. This is impossible: remove the Frobenius power of the nonconstant reduction, which preserves parity, and apply Riemann–Hurwitz. A separable map of degree $b$ with at most two poles has total different away from poles at most $b$, so at least $(d'-2)b>0$ of its marked preimages are odd.

### 5.2 An interpolation identity

We use the following elementary interpolation pair over $\mathbf F_p$.

For $d<p$ and an integer $0\le e\le d-2$ with $d+e+1\le p$ put

```math
 P_j(T)=\Delta^j\left(\binom{T}{j}\binom{T-d}{j}\right),\qquad
 B_j(T)=\sum_{i=0}^{d-1} P_j(i)\frac{F_d(T)}{T-i}
 \quad(j=e,e+1).
```

Here $\Delta Q(T)=Q(T+1)-Q(T)$. These polynomials are integral at $p$, $\deg P_j=j$, and their leading coefficients $(2j)!/(j!)^3$ are units. In characteristic zero and modulo $p$,

```math
 \sum_{i=0}^{d-1}i^a P_j(i)=0\quad(0\le a<j),\qquad
 \sum_{i=0}^{d-1}i^j P_j(i)=j!\binom{d+j}{2j+1}.
```

Indeed expand the differences and regroup by $u=i+s$ for shift $s$. The undifferenced product vanishes at $0,\ldots,j-1$ and $d,\ldots,d+j-1$; on $j\le u<d$ the inner sum of $(u-s)^a$ with the signed binomial coefficients vanishes for $a<j$ and equals $(-1)^j j!$ for $a=j$. Then use $\binom{u-d}j=(-1)^j\binom{d+j-1-u}j$ and Vandermonde. Thus $\deg B_j\le d-1-j$ by expanding $B_j/F_d$ at infinity; the coefficient in that degree is the displayed moment, a unit if $d+j<p$. When $d+j=p$ we only need the upper bound. The leading coefficients of $P_j$ are units also at this endpoint since $j\le d-1$ and hence $2j<p$. Moreover $B_j(i)=P_j(i)F'_d(i)$. In particular

```math
                 P_e B_{e+1}-P_{e+1} B_e
```

is a nonzero scalar multiple of $F_d$ even after reduction, since the second product has degree $d$ with nonzero leading coefficient, the first degree at most $d-2$, and all $d$ marks are roots.

For later use define

```math
 B_{d,H}(Z)=\sum_{i=0}^{d-1}H(i)\frac{F_d(Z)}{Z-i},
 \qquad G_d(Z)=\prod_{i=d}^{p-1}(Z-i).
```

Thus $B_j=B_{d,P_j}$. We have $B_{d,H}(i)=H(i)F'_d(i)$ at each mark in characteristic zero. Modulo $p$, $B_{d,G_d}=-1$, by differentiating $F_dG_d=Z^p-Z$ at the marks and using $\deg B_{d,G_d}<d$.

### 5.3 The local bound

Apply these formulas in characteristic zero before reducing when needed. On a disk from Section 4 with just one nonconstant reduction, call that map $f$, with $d$ marks and reduction degree $a>0$. All the marked points of the other map have one label there, since $p>L$ and the reduction is constant. Subtract that label and divide by a scalar of norm equal to the norm of the difference, denoting the resulting map by $g$ and its reduction degree by $b>0$. Both maps have norm one. Write $u$ for the number of common odd points on this disk, and put

```math
              da=u+2q,\qquad b=u+2s.
```

These follow by counting the marked points, including the $a$ points with multiplicity above each of the $d$ marks. For the derivative zero counts $C_f,C_g$ there, $q\le C_f,\ s\le C_g$.

Take $e=w_d-1$ in the interpolation pair and use the two differential coefficients in the unit-disk parameter

```math
              F_d(f)P_i(f)g'-B_i(f)g f',\qquad i=e,e+1 .
```

Both have at least $2u+q+s$ zeros counted with multiplicity on the disk, unless identically zero. At a common odd point of orders $v,v'$ the local order is at least $v+v'-1$, which suffices for $2+\lfloor v/2\rfloor+\lfloor v'/2\rfloor$ except when $v=v'=1$; then the first terms cancel by $B_i(k)=P_i(k)F'_d(k)$. At a common even point the order $v+v'-1$ suffices for $(v+v')/2$, and at a singly marked point a positive even order $v$ contributes $v-1\ge v/2$.

Divide both expressions by a scalar of norm $\max(\|f'\|,\|g'\|)$. At least one normalized derivative is nonzero after reduction. By the determinant in the interpolation formula at least one differential coefficient survives: the matrix on the two reduced derivatives has determinant a nonzero constant times $F_d(\bar f)^2\bar g$. The degree of that surviving reduction is at most

```math
              \max((d+i)a+C_g,\ (d-1-i)a+b+C_f).
```

Each derivative surviving in it has the degree given by its own critical count. The lower bound on zero count therefore implies either

```math
       \left(1-\frac{i}{d}\right)u
          \le (1+2i/d)q+C_g-s,
 \quad\text{or}\quad
       \frac{i+1}{d}u
          \le (1-2(i+1)/d)q+C_f+s .
```

Since $2(i+1)\le d$, both bounds allow $q\le C_f$ on the right. Together with $s\le C_g$ and $i=w_d-1,w_d$ they give $u\le A_d C_f+B_d C_g$.

### 5.4 A logarithmic derivative estimate

We prove the alternative bound

```math
              u\le K_d C,\qquad C=C_f+C_g .                  \tag{3}
```

Let $\sigma,\tau$ be the reductions of $f',g'$ normalized by the same larger norm as above. The same zero count applies to

```math
             F_d(f)H(f)g'-B_{d,H}(f)g f'                      \tag{4}
```

for any $p$-integral polynomial $H$. If only $\tau$ survives use $H=1$; comparison of degrees gives $2u+q+s\le da+C_g$, so $u\le q+C_g-s\le C$. If only $\sigma$ survives use $H=G_d$, obtaining $2u+q+s\le b+C_f$, again sufficient.

Thus both survive. Over the residue field set

```math
          K=\frac{F_d(\bar f)\tau}{\bar g\sigma},
          \qquad \bar f=U^z
```

where $z$ is a power of $p$ and $U$ is separable. For a finite residue point $\xi$, let $u_\xi,q_\xi,s_\xi$ count the contributions to $u,q,s$ from its residue class. Put $\gamma_\xi=\operatorname{ord}_\xi\sigma$, $\delta_\xi=\operatorname{ord}_\xi\tau$. These are the derivative zero counts there because both derivatives survived; in particular $\gamma_\xi\ge q_\xi$ and $\delta_\xi\ge s_\xi$. Define

```math
   A_\xi=q_\xi+\delta_\xi-s_\xi,\qquad
   B_\xi=s_\xi+\gamma_\xi-q_\xi,\qquad
   A=\sum_\xi A_\xi,\quad B=\sum_\xi B_\xi .
```

Both local quantities are nonnegative, $A+B=C$, and $\operatorname{ord}_\xi K=A_\xi-B_\xi$, since $F_d(\bar f)$ and $\bar g$ have orders $u_\xi+2q_\xi,u_\xi+2s_\xi$. With $e=\sum_\xi\min(A_\xi,B_\xi)$ the finite positive and negative orders total $A-e,B-e$. Thus $\deg K=\max(A,B)-e$.

At any $\xi$ with $u_\xi>\min(A_\xi,B_\xi)$, we have $A_\xi=B_\xi$ and, writing $i=\bar f(\xi)$,

```math
       \operatorname{ord}_\xi(K-F'_d(i))
                     \ge u_\xi-\min(A_\xi,B_\xi).           \tag{5}
```

Indeed in (4) with $H=1$ the reduced summands have orders $u_\xi+q_\xi+s_\xi+A_\xi$ and $u_\xi+q_\xi+s_\xi+B_\xi$. Their difference has order at least $2u_\xi+q_\xi+s_\xi$ by the original marked points in this residue class, also when it vanishes identically. The orders must agree. Divide by $\bar g\sigma$ and use that $\bar f-i$ has order $u_\xi+2q_\xi$.

**If $K$ is not a $z$th power.** Then $K=V^v$ for a separable $V$ and a power $v\le z/p$ of $p$. At a point in (5) its left side is $v$ times the local degree of $V$, hence at most $v$ times one plus the local different exponent. There are at most $da/z$ relevant points, being marked points of $U$. Riemann–Hurwitz gives

```math
             u\le e+da/p+2\deg K\le 2C+da/p .
```

Since $da=u+2q\le u+2C$, we obtain $u\le (2p+2)C/(p-1)\le 2dC/(d-3)$.

**If $K$ is a $z$th power, including constant $K$.** We first show

```math
                           2q\le C+a .                       \tag{6}
```

At a simple marked point of $U$, $u_\xi+2q_\xi=z$. If $\operatorname{ord}_\xi K\le0$ then $2q_\xi\le\gamma_\xi-\delta_\xi+2s_\xi\le\gamma_\xi+\delta_\xi$. Otherwise that order is at least $z$, so

```math
        2q_\xi-2s_\xi+\delta_\xi-\gamma_\xi\ge z\ge 2q_\xi .
```

Thus $\delta_\xi\ge\gamma_\xi+2s_\xi$ and the same bound on $2q_\xi$ follows from $q_\xi\le\gamma_\xi$. At a marked point of $U$ of multiplicity $\ell\ge2$ the excess $2q_\xi-\gamma_\xi-\delta_\xi$ is at most $q_\xi\le z\ell/2\le z(\ell-1)$. These last bounds sum to at most $a$ by the different estimate for $U$, a separable polynomial of degree $a/z$. This proves (6).

Put $k_0=\min(d-1,p-d)$. Use $P_i,B_i$ from Section 5.2 for $0\le i\le k_0$, replacing the last $P_{k_0}$ by $G_d$ and its partner by $B_{d,G_d}$ if $k_0=p-d$. Consecutive determinants are still nonzero multiples of $F_d$: when replacing the last pair, its degrees are $k_0,0$ and the leading coefficient of $B_{k_0-1}$ is nonzero. In either case the last $B_{k_0}$ is a nonzero constant modulo $p$.

For any $1\le w\le k_0$ at least one of the two normalized forms (4) with indices $w-1,w$ survives. Comparing degrees as in Section 5.3, using $A=q+C_g-s$, $B=s+C_f-q$, gives

```math
        u\le\max(A+wa,B+(d-w)a),\qquad
        w_*=\frac{da+B-A}{2a}.
```

If $1/2\le w_*\le k_0+1/2$, take a nearest admissible integer, obtaining $2u\le C+da+a$, or $u\le C+2q+a$. If $w_*<1/2$, then $A>B+(d-1)a$ and $u\le da<dC/(d-1)$. If $w_*>k_0+1/2$, use the last form alone. If it survives, its second polynomial is constant and $u\le\max(A+k_0 a,B)$. Here $B\le C$ and $2(A+k_0a)<C+da-a$. If it vanishes modulo $p$, then

```math
            K=B_{k_0}(\bar f)/P_{k_0}(\bar f).
```

Its finite poles have total degree $k_0a$, so $B\ge k_0a$ and $u\le dC/k_0$. This is at most $K_d C$. In the remaining bound $u\le C+2q+a$, (6) implies $u\le2C+2a$ and $(d-1)a\le u+C$. This gives $u\le2dC/(d-3)$ and completes (3).

Consequently, if $c_X,c_Y$ are the total derivative zero counts on all disjoint disks with only one active map, the number of points of $\Omega$ there is at most $S c_X+T c_Y$. Neither separable reduction nor a bound on $m,n$ was assumed.

## 6. When both reductions are active

### 6.1 The separable maps

On a disk with two active maps remove the largest Frobenius powers from their reductions to get separable polynomials $U,V$. We also apply this argument to Laurent reductions on a circle, with poles contained in $\{0,\infty\}$. The square relation $F_h(U)F_L(V)=\square$ survives: initially every factor has norm one and the product is a square of norm one, and removal of the Frobenius powers preserves parity because $p$ is odd and all marks lie in the prime field. Put

```math
           M=\deg U,\quad N=\deg V,\quad D'=\max(M,N),\quad H=\max(hM,LN).
```

Let $v$ count common odd marked points where both values are finite, including either of $0,\infty$ if appropriate. Then

```math
           v\ge\max((h-2)M,(L-2)N)\ge
           \max\big((h-2)D',(1-2/h)H\big).                   \tag{7}
```

Indeed if $U$ has two poles, no odd marked point of $U$ is hidden by a pole of $V$. If it has just one pole, the total different away from that pole is at most $M-1$ by Riemann–Hurwitz, which saves two odd points, while at most one can be hidden by a pole of $V$. Exchange the maps for the other bound. In particular $N/M\le h/(L-2)$ since $v\le\min(hM,LN)$.

For (A) consider $W=(V^p-V)dU-(U^p-U)dV$. For (I) use, with $d=h$ in Section 5.2,

```math
            F_h(U)P_i(U)dV+B_i(U)(V^p-V)dU,\qquad i=j,j+1 .
```

At least one of this pair is nonzero by separability and the determinant. At a pole of either map let $\alpha,\beta$ be the respective pole orders, zero for a regular map. For the two tests, respectively, an upper bound for the pole order of these differentials is one plus

```math
     \max(p\alpha+\beta,p\beta+\alpha),
      \qquad
     \max((h+i)\alpha+\beta,(h-i)\alpha+p\beta).
```

For a nonzero differential the sum of the indicated maxima over all poles must be at least

```math
       v+\frac{hM+LN}{2}\ \ge\
             \max\big((2h-3)D',(2-3/h)H\big).                \tag{8}
```

To see this, at a common finite odd point of orders $a,b$ the zero order is at least $1+(a+b)/2$. For $(a,b)=(1,1)$ use cancellation of the first-order terms, since $(V^p-V)'=-V'$ and $B_i(k)=F'_h(k)P_i(k)$; for other odd orders use $a+b-1$. Other jointly finite marked points contribute at least $(a+b)/2$, putting zero for absent orders, by evenness. If $U$ has a pole and $V$ is marked to order $b$, the allowed pole order improves by at least $b$: both $V^p-V$ and $dV$ contribute the required extra vanishing relative to the bound. Likewise if $V$ has a pole and $U$ is marked. These are signed order estimates, even if the adjusted upper bound is negative. This accounts for at least half of the omitted multiplicities. The extra one at each of at most two poles cancels against the degree $-2$ of a rational differential on the line. Finally use $\min(hM,LN)\ge v$ and (7).

For polynomials in a common coordinate the upper bounds sum to at most $kH$ in (I) and $(p+1)D'$ in (A). Thus (I) excludes such a simultaneous reduction, while (A) forces $W=0$.

### 6.2 The zero differential

Suppose $W=0$, also allowing Laurent reductions. Differentiating $(V^p-V)/(U^p-U)=dV/dU$ shows the derivative of this ratio vanishes. Over $\overline{\mathbf F}_p$ rational functions with zero derivative are $p$th powers, so write $dV/dU=a^p$ and $V-a^pU=b^p$. Then $W=0$ implies $V^p=a^p U^p+b^p$, giving

```math
                V=aU+b=a^p U+b^p,\qquad dV=a^p dU.          \tag{9}
```

Assume $a,b$ are not both constant. For $i,j\in\mathbf F_p$, the function $E_{ij}=ia+b-j$ cannot vanish identically, since then $V-j=a(U-i)=a^p(U-i)$ forces constants. Its degree is at most $(M+N)/p$ by

```math
             (ia+b)^p=(V\,dU+(i-U)dV)/dU.
```

Indeed the coefficients of the differentials relative to $dt/t$ have exponents in $[-(\alpha_0+\beta_0),\alpha_\infty+\beta_\infty]$, of width $M+N$.

A missing value is a prime-field value outside the respective set of marks. At each point let $e_U,e_V$ be the local degrees, $m_U$ equal to $e_U$ for a missing value of $U$ and zero otherwise, and $c_U$ the order of $dU$ in a local parameter when $U$ is finite, zero at a pole. Define $m_V,c_V$ analogously. We claim

```math
           m_U+m_V\le c_U+c_V+2\mathbf1_{\text{both missing}}. \tag{10}
```

If only $U=i$ is missing and $V$ is a mark, then $e_V$ is even, so the right side is at least $e_U-1+e_V-1\ge e_U$. If instead $V$ is finite outside $\mathbf F_p$, $W=0$ gives $c_U=e_U+c_V$. For a pole of $V$ of order $\beta$ we have $c_U=e_U+\operatorname{ord} dV+p\beta\ge e_U+(p-1)\beta-1$. Use symmetry when only $V$ is missing. If both are missing, the different exponents are at least $e_U-1,e_V-1$, proving (10).

Each point with both missing values $i,j$ is a zero of $E_{ij}$. In fact

```math
     E_{ij}=V-j-a(U-i),\qquad E_{ij}^p=V-j-a^p(U-i).
```

When $a$ is regular this follows immediately. If $a$ has pole order $\ell>0$ and $e_U<\ell$, comparing orders gives $p(e_U-\ell)=e_U-p\ell$, impossible. If $e_U=\ell$ only the second right side has a pole, again impossible. Thus $e_U>\ell$ and the first equation gives the desired zero.

Summing (10), charging the different only once for each map, gives

```math
 PM+QN\le (M+N)(1+2PQ/p).
```

But $(PM+QN)/(M+N)\ge Q+(L-h)(L-2)/(h+L-2)$ by $N/M\le h/(L-2)$. This contradicts (A). Hence $a,b$ are constants, in $\mathbf F_p$ by (9), and $a\ne0$.

### 6.3 Lifting the labels to integer lines

Compare the image of the $h$ marks under $i\mapsto ai+b$ with the $L$ marks. Each value in the symmetric difference requires only even local degrees in its fiber, costing at least $M/2$ of the different away from poles. Thus the difference has size at most two, and at most one for polynomials since then at most $M-1$ is available. This already excludes $L>h+2$, and $L=h+2$ for polynomials.

For $L=h$ at most one short mark misses, and for $L=h+1,h+2$ none misses. Let $d=\min(a,p-a)$ with the representative $1\le a<p$. By intersecting two circular intervals, exactly $\min(d,L,Q)$ of the longer interval's residues leave on this step. If $h=L$, at least $h-3$ adjacent pairs map inside, so $d\le3$ by $Q\ge6$. Successive matched indices differ by at most two. They cannot wrap: $2d\le6$ whereas crossing the complement requires at least $Q+1$. Thus $d(h-2)\le L-1$ and $d=1$. For $L=h+1,h+2$, all $h-1$ adjacent pairs match, so $d\le L-h+1$ by $Q\ge L-h+2$. Again there is no wrap, and $d(h-1)\le L-1$ forces $d=1$.

Each point of $\Omega$ in this disk or circle therefore has integer labels on one fixed line $Y=X+c$ or $Y=h-1-X+c$. Indeed the labels stay in the prime field through Frobenius removal and their integer representatives do not wrap. In the polynomial case $c=0$ if $h=L$, and $c=0,1$ if $L=h+1$. There are at most $A_0$ lines for all polynomial reductions together. For a given Laurent reduction there is still only one line, with $|c|\le1$ if $L=h$ and $0\le c\le L-h$ otherwise. No such identity holds globally, since a negative slope contradicts the simultaneous positive limits and a positive slope forces overlap. The proportional pole orders bound the number of points on any one line by $\max(m,n)\le D$.

## 7. Counting on a common boundary circle

### 7.1 The case left by the disks

Only the Laurent case can have points left on circles of radii in $I$. For a nondegenerate interval, both reductions are constant in its interior, since every nonconstant monomial has strictly monotone norm. At an endpoint where one reduction is constant, any point of $\Omega$ there has the corresponding label given by the reduction of that map's constant coefficient. This also holds in the interior. Thus all such points lie in at most one $X$-fiber and one $Y$-fiber, costing at most $2D$. If both maps are active at an endpoint they reduce to polynomials in a common coordinate, because the terms in the opposite direction have norm strictly less than one. Section 6 applies. For a singleton, one constant reduction again costs at most $D$ and simultaneous polynomial reductions in a common coordinate are covered by Section 6.

In all these cases, or if $I$ is empty, we have $|\Omega|\le(S+rT+2+A_0)D$, impossible by (1). It remains to consider a singleton with both maps active and at least one pole in each direction. Scale the radius to one. Let $u$ count the points of $\Omega$ on the circle; we can likewise stop if $u\le2D$. From now on $u>2D$.

### 7.2 Directional counts

Let $\alpha_i,\beta_i$ be the pole orders of the actual reductions $\bar X,\bar Y$ in directions $i=0,\infty$, zero for absent poles. In Sections 7–8 these orders include Frobenius powers. Write

```math
    A=\alpha_0+\alpha_\infty,\quad B=\beta_0+\beta_\infty,\qquad
    g_i=h\alpha_i,\quad k_i=L\beta_i .
```

Let $E_i$ be the order of $F_h(\bar X)$ at $i$ when $\bar X$ is finite, zero otherwise; define $J_i$ for $\bar Y$ likewise. Write $u_i$ for the number of points of $\Omega$ on side $i$, meaning the open disk toward $i$ with the pole removed. For $X,Y$ respectively let $q,q'$ be the sums of the floors of half the marked orders on the circle, and $q_i,s_i$ the corresponding sums on side $i$. By the critical point counts

```math
              Q_X=q+\sum_iq_i\le m,\qquad Q_Y=q'+\sum_i s_i\le n .
```

Factoring on the two disks and the circle gives

```math
 \begin{aligned}
  g_i-E_i&=hm/2-u_i-2q_i,& k_i-J_i&=Ln/2-u_i-2s_i,\\
  hA-\sum_i E_i&=u+2q,& LB-\sum_i J_i&=u+2q',\\
  (hm-Ln)/2&=Q_X-Q_Y .
 \end{aligned}                                                   \tag{11}
```

For example after multiplying $F_h(X)$ by $t^{hm/2}$ the zero count in the open disk at zero is $hm/2+\operatorname{ord}_0 F_h(\bar X)$, the order of its reduction. Use $1/t$ for the opposite side. For distinct $i,\nu$, (11) gives

```math
         (g_i-E_i)+(k_\nu-J_\nu)=u+Q_X+Q_Y-2q_i-2s_\nu .
```

Consequently

```math
 \max(hA,LB,g_i+k_\nu)\le u+2\max(Q_X,Q_Y)\le u+2D,
 \qquad |g_i-k_i|\le m+n.                                    \tag{12}
```

Indeed if both $\alpha$'s are positive then $hA=u+2q$. Otherwise the sole pole on side $i$ has $\beta_\nu>0$ on the other side and $hA\le g_i+k_\nu\le u+Q_X+Q_Y$. Similarly for $LB$. For $g_i+k_\nu$ use the cross sum if both orders are positive and the individual bounds otherwise. If $k_i>g_i$ then $J_i=0$ and (11) yields $k_i-g_i\le Q_Y-Q_X+2q_i-2s_i\le Q_X+Q_Y$. Exchange coordinates for the other direction.

Let $C_{X,i},C_{Y,i}$ count the critical points on side $i$ away from the pole, with multiplicity. They are at least $q_i,s_i$, respectively. Divide the two logarithmic-parameter coefficients $\delta X=tX'(t)$ and $\delta Y=tY'(t)$ by the same scalar of norm $\max(\|\delta X\|,\|\delta Y\|)$ at radius one and reduce to Laurent polynomials $\sigma,\tau$. At least one survives. If $\sigma\ne0$ its leading pole exponent at $i$, a zero counting negatively, is

```math
                              m/2-C_{X,i}.                    \tag{13}
```

Indeed $\delta X$ has original pole order $m/2$ in characteristic zero, and we apply the open-disk root count to it after clearing that pole. For $\tau\ne0$ use $n/2-C_{Y,i}$. No equality of the two derivative norms is assumed.

### 7.3 The affine lines and the circle

Write $\bar X=U^{z_X}$, $\bar Y=V^{z_Y}$ as in Section 6. Since $u\le hA,LB\le u+2D$ and $\min(hM,LN)\ge(1-2/h)\max(hM,LN)$ by (7), both $z_X/z_Y$ and its reciprocal are at most $2/(1-2/h)<3$. Thus the two powers of $p$ agree; denote the common power by $z_0$.

In (A), $W$ on the separable maps is not zero, or Section 6 would put all $u>2D$ points on a single line. If $\alpha_i\ge\beta_i$ in both directions its pole contribution in (8) is at most $(p+1)D'$, again impossible. The reverse dominance is impossible too. Thus dominance is strictly opposite in the two directions. For each of the at most $A_0$ candidate lines from polynomial reductions, the Laurent function $Y\pm X-c$ has norm one and its reduction has pole orders $\max(\alpha_i,\beta_i)$: no leading term cancels. It has therefore already used at least $A\ge u/h$ of its at most $D$ zeros on the circle, with multiplicities. The polynomial reductions can contribute at most $A_0(D-u/h)$ points elsewhere. In (I) this holds trivially since $A_0=0$.

The one-active-map disks use at most $m-q,n-q'$ critical points respectively. Thus

```math
 |\Omega|\le S(m-q)+T(n-q')+A_0(D-u/h)+u .
```

By (1)–(2) it remains to show

```math
                          \eta u\le Sq+Tq'+\Lambda D.          \tag{14}
```

## 8. Differentials lifted before reduction

For (A) put $H=G_h$; for (I) use both $H=P_\ell$ with $\ell=j,j+1$ and $d=h$. Take the expression

```math
      F_h(X)H(X) B_{L,G_L}(Y)\,\delta Y
           -F_L(Y)G_L(Y)B_{h,H}(X)\,\delta X .               \tag{15}
```

Before reduction it has at least $2u+q+q'$ zeros on the unit circle, unless identically zero. At a common simple point $X=i,Y=k$ the two first-order coefficients share the factor $F'_h(i)H(i)F'_L(k)G_L(k)$ times the two local linear coefficients and the nonzero source parameter. This equality holds in characteristic zero. All other orders use the same count as in Section 5.3.

Normalize (15) by the scalar of (13) and reduce. A surviving expression must have at least $2u+q+q'$ zeros in the residue field's multiplicative group by the circle root count. In (I) at least one survives since the matrix on $\sigma,\tau$ has determinant a nonzero constant times $F_h(\bar X)^2(\bar Y^p-\bar Y)$.

### 8.1 A nonzero reduction

For the surviving index in (I) put $b=h-1-\ell$. In (A) put $\ell=P$ and $b=0$, using $B_{h,G_h}\equiv-1$. In direction $i$ an upper bound on the leading pole exponent of the reduced expression is the maximum of

```math
   (g_i-E_i)+\ell\alpha_i+n/2-C_{Y,i},
   \qquad
   (k_i-J_i)+b\alpha_i+Q\beta_i+m/2-C_{X,i}.
```

Omit terms with a vanishing derivative reduction. These bounds use $\deg B_{h,H}\le b$ after reduction and the exact orders of the two marked polynomials, including directions with finite value. A zero of $G_d$ can only help.

The sum of the two leading pole exponents is the Laurent exponent width and bounds the number of nonzero zeros. Since $2u+q+q'=u+\sum_i(g_i-E_i+k_i-J_i)/2$, subtract half this local sum and use (11) and the critical bounds. With $d_0=(hm-Ln)/4$, this gives

```math
 u\le\sum_i\max\big(d_0-q_i+\ell\alpha_i+n/2,\
                     -d_0-s_i+b\alpha_i+Q\beta_i+m/2\big). \tag{16}
```

In both tests $\ell/h\le R$ and $b/h+Q/L\le R$.

If the first term wins twice, using $2d_0=Q_X-Q_Y$ gives

```math
        u\le q+n+\ell A\le q+rD+R(u+2D).
```

If the second wins twice, (12) gives

```math
\begin{aligned}
 u&\le q'+m-Q_X+bA+QB\\
  &\le q'+D+Ru+2R\max(Q_X,Q_Y)-Q_X\\
  &\le q'+D+Ru+\max(2R-1,2Rr)D .
\end{aligned}
```

After rearranging and subtracting $Sq+Tq'$, these cost at most $C_1 D,C_2 D$ respectively, using $q\le D$, $q'\le rD$.

If the first term wins in direction $i$ and the second in $\nu\ne i$ then

```math
           u\le(m+n)/2+\ell\alpha_i+b\alpha_\nu+Q\beta_\nu .
```

In (A) the last three terms are at most $R(g_i+k_\nu)\le R(u+2D)$. In (I) with $\alpha_i=0$ use $bA+QB\le R(u+2D)$; with $\alpha_\nu=0$ use $\ell\alpha_i+Q\beta_\nu\le R(g_i+k_\nu)$. These cost at most $C_3D$. Finally in (I) if both $\alpha$'s are positive, $hA=u+2q$, so

```math
  \ell\alpha_i+b\alpha_\nu+Q\beta_\nu
              \le RhA+\theta(k_\nu-g_\nu)\le R(u+2q)+\theta(m+n).
```

Rearranging gives the last term in the definition of $\Lambda$ for (I). Thus $u\le Sq+Tq'+C(R)D$ in (A), or $u\le Sq+Tq'+\Lambda D$ in (I). Both imply (14).

### 8.2 Vanishing in the affine test

If the normalized expression in (A) vanishes, both $\sigma$ and $\tau$ are nonzero, and

```math
             \sigma(\bar Y^p-\bar Y)=\tau(\bar X^p-\bar X).
```

This is not the equation $W=0$ on the separable maps. We use only pole orders. If $\beta_i>\alpha_i$ then

```math
       p(\beta_i-\alpha_i)\le(n-m)/2+C_{X,i}-C_{Y,i}\le(m+n)/2
```

by (13). The reverse bound holds when $\alpha_i>\beta_i$. Adding at most one directional excess to the larger total gives

```math
                 \sum_i\max(\alpha_i,\beta_i)\le\max(A,B)+(m+n)/(2p).
```

For the nonzero differential $W$ of Section 7.3, the pole sum in (8) is

```math
 \frac{A+B+(p-1)\sum_i\max(\alpha_i,\beta_i)}{z_0}
           \le(p+1)D'+\frac{(p-1)(m+n)}{2pz_0}.
```

It is at least $(2h-3)D'$ by (8). As $u\le h z_0D'$, we get

```math
               u\le\frac{(p-1)(1+r)hD}{2p(2h-p-4)},
```

which implies (14). This concludes the proof of Proposition 2. □

## 9. The finite check and the two infinite ranges

Every terminating decimal below denotes the exact rational it represents. The appendix gives a certificate by direct search for all $15\le h\le L<600$. For $L\ge600$ use the original $A_d,B_d$ of Section 3 even at even lengths.

**Comparable lengths: $5L<7h$.** Here $h\ge429$. Choose $1.5h<p<1.8h$ by Nagura's theorem [3]. Then $Q>0.1h$ and

```math
     Q-2PQ/p=Q(2h-p)/p>h/90>1,\qquad p<2h-4 .
```

With $w_d=\lfloor d/16\rfloor$ we have $d/17\le w_d<Q$ and $A_d,B_d\le32$, so $S+rT\le64$. Since $R<0.8$, $r\le1$, the first two terms of $C(R)$ are at most $2.6/0.2+5=18$, and the third at most $2.6/0.2=13$. The other bound in (A) is at most $h/(0.2h-4)<6$. Hence (1) holds since $64+18+4<h-2$.

**Separated lengths: $5L\ge7h$.** Choose $1.225L<p\le1.265L$. For $x=1.225L\ge735$ the sieve in the appendix checks $(x,(253/245)x]$ up to four million, and above this Dusart [2, Proposition 6.8] gives the smaller factor $1+1/(25\log^2 x)$.

Take $w_h$ nearest to $0.4h$, $w_L=\lfloor0.22L\rfloor$ and $j=\lfloor0.6325h\rfloor$. These choices are admissible: $2(w_h+1)\le0.8h+3\le h$, $w_L<Q$, $2(w_L+1)\le0.44L+2\le L$, and $h+j+1<1.715h\le1.225L<p$. We have

```math
 0.366\le w_h/h\le0.434,\qquad 0.218\le w_L/L\le0.22 .
```

Thus $A_h,B_h<3.5$, whereas $S=B_L\in[1/0.22,1/0.218]$ and $T=A_L\in[2/0.22-2,2/0.218-2]$. In particular $4.5<S<4.59$, $7<T<7.18$. Also

```math
 k\le1+0.6325+1/15+1/600<1.702<2-3/h,\qquad
 R\le0.6325+1/15<0.7 .
```

The positive parts in $C(R)$ vanish. Explicit upper bounds for $C_1,C_2,C_3$ and the final expression for (I) are respectively

```math
 \frac{r+1.4}{0.3},\quad
 \frac{1+\max(0.4,1.4r)}{0.3},\quad
 \frac{(1+r)/2+1.4}{0.3},\quad
 \frac{0.765(1+r)}{0.3}+\frac{14}3-4.5 .
```

If $15\le h\le34$ then $r\le32/598<0.054$. These four numbers are below $6.5$, and $S+rT<4.59+0.054\cdot7.18<5$. Thus $S+rT+\Lambda<11.5<13\le h-2$. For $h\ge35$, $r\le5/7$ gives $\Lambda<8$ and $S+rT<4.59+(5/7)7.18<10$. This again gives (1), completing the proof of Theorem 1. □

## A. Certificate for the numerical inequalities

Run `python3 verify.py` with assertions enabled. Of the $585\cdot586/2=171\,405$ pairs of lengths below $600$, the added range accounts for

```math
 \sum_{h=15}^{34}(600-h)=20\cdot600-10(15+34)=11\,510;
```

the other $159\,895$ pairs are rechecked with the same tests. The search order is immaterial: one witness suffices per pair. In the interval sieve, before testing primality of $x$ in reverse order, $p$ is the least prime strictly above that integer. The inequalities extend to real $x$ by taking its floor. Both output lines must report `failed: []`.

[Download the verification script](verify.py).

**Acknowledgment.** OpenAI Dot developed the proof and assisted with verification and writing.

## References

1. M. Bauer and M. A. Bennett. [On a question of Erdős and Graham](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf#page=6). L'Enseignement Mathématique (2) 53 (2007), 259–264.
2. P. Dusart. [Estimates of some functions over primes without R.H.](https://arxiv.org/pdf/1002.0442#page=8) arXiv:1002.0442 (2010), Proposition 6.8.
3. J. Nagura. [On the interval containing at least one prime number](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article/-char/en). Proc. Japan Acad. 28 (1952), 177–181.
4. OpenAI. [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). Preprint, 11 December 2026, Theorem A, commit 0a7d702.
5. C. L. Siegel. *Über einige Anwendungen diophantischer Approximationen*. Abh. Preuss. Akad. Wiss., Phys.-Math. Kl. (1929), no. 1.

