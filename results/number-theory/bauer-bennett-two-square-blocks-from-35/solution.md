# Square Products of Two Disjoint Blocks of Consecutive Integers

Alexey Kravatskiy · [OpenSmallProblems](https://opensmallproblems.github.io/) · 15 December 2026

## Abstract

Fix two lengths, each at least $35$. Assuming the truncated Vojta inequality, we prove that only finitely many disjoint pairs of blocks of consecutive positive integers of these lengths have square product. This establishes the large-length range of a question of Bauer and Bennett. Siegel's theorem reduces exceptional families to rational functions with at most two common poles. The main step is a $p$-adic obstruction independent of their degrees: we compare odd preimages on disks using discrete orthogonal polynomials, and on the remaining circles by counting zeros on both sides.

## 1. The problem

Bauer and Bennett [1, p. 264] suggest that two disjoint blocks of fixed lengths $4\le h\le L$ yield a square product only finitely often. They exhibit infinite families at shorter lengths and report an argument of P. G. Walsh, communicated privately, in support of $(4,4)$ via the $abc$ conjecture. We treat a different range.

**Theorem 1.** Assume the truncated Vojta inequality in [4, Theorem A]. For each fixed pair of integers $35\le h\le L$ there are at most finitely many positive integer pairs $x,y$ with $x+h\le y$ or $y+L\le x$ and

```math
        \prod_{i=0}^{h-1}(x+i)\prod_{j=0}^{L-1}(y+j)=z^2,\qquad z\in\mathbf Z .
```

The statement is about fixed lengths, not a uniform bound as they vary. It does not settle the full question starting at $4$. The argument uses Siegel's theorem only for finiteness and gives no numerical upper bound on the starts. We use Theorem A as an external input, without verifying it here.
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

## 3. Two sufficient tests

**Proposition 2.** For $20\le h\le L$, suppose there exist a prime $p>L+1$ and integers $w_h,w_L$ as below satisfying either the affine or the interpolation test. Then the rational functions of Section 2 cannot exist.

For each $d=h,L$ choose an integer $w_d\ge1$ with $d+w_d<p$ and $2(w_d+1)\le d$. Define

```math
 A_d=\max\left(\frac{3d}{d-w_d}-2,\frac{2d}{w_d}-2\right),\qquad
 B_d=\max\left(\frac d{d-w_d},\frac d{w_d}\right).
```

Set

```math
 B=\max(A_h,B_L)+\max(A_L,B_h).
```

**Affine test.** Put $P=p-h,\ Q=p-L$. Require

```math
 Q(2h-p)>2p+5,\quad p<2h-7,\quad
          \big(L>h+2\ \text{or}\ Q\ge6\big).
```

Set $\lambda_0=2(p+1)/(2h-p-7)$ and $A_0=6$ if $L\le h+2$, zero otherwise. Require

```math
            B+\max(3,\lambda_0)+A_0<h-2.                 \tag{A}
```

**Interpolation test.** Choose $0\le j\le h-2$ with $h+j+1<p$ and put

```math
   k=\max\left(1+\frac{j+1}h+\frac1L,\ 1-\frac jh+\frac pL\right).
```

Require $k<2-6/h$. Set $\lambda_0=2k/(2-6/h-k)$ and require

```math
                 B+\max(3,\lambda_0)<h-2 .                \tag{I}
```

Sections 4–7 prove Proposition 2; Section 8 supplies the parameters for Theorem 1.

## 4. Odd preimages and maximal disks

Put $D=\max(m,n)$. The common set $\mathcal B$ of points away from the poles where $F_h(X)$ and $F_L(Y)$ vanish to odd order has size at least $(h-2)D$. These two sets agree because the product is square. Each projection has total ramification away from its poles at most its degree, by Riemann–Hurwitz (for $X$ this is $2m-2-(m-s)\le m$), and replacing each marked multiplicity $e$ by its parity costs at most $2(e-1)$. Call a point marked for a map if it is a preimage of one of the respective integer roots. More generally, for any subset $S$ away from the poles, let $\Delta(S)$ be the number of zeros of $F_h(X)$ with multiplicity in $S$ minus the corresponding number for $F_L(Y)$. The common odd contributions cancel. Consequently

```math
     -2n\le\Delta(S)\le 2m,\qquad
      \Delta(S)+\Delta(S^{c})=hm-Ln.                       \tag{1}
```

On a closed $p$-adic disk of radius in the value group, use an affine change of variable to identify it with the unit disk. The norm is the maximum absolute value of the resulting coefficients. Then the reduction degree of a nonzero polynomial divided by a scalar of its own norm is its number of zeros on the disk with multiplicity. This follows by factoring and multiplicativity of the Gauss norm: factors with exterior roots reduce to constants after normalization. The same holds for a Laurent polynomial if the disk avoids zero with radius less than the absolute value of its center; the monomial denominator then has constant nonzero normalized reduction. In particular we can count actual characteristic-zero critical points by applying the rule to a derivative normalized by *its own* norm, even if the map has inseparable reduction.

For polynomials, around each point of $\mathcal B$ take the largest closed disk where both maps have norm $\le1$. Such disks exist, are disjoint or identical, and on each at least one map has nonconstant reduction. Indeed a disk norm is the product of the leading absolute coefficient and the maxima of the radius and the root distances. The last admissible radius belongs to the value group by the finite rational slopes, and a constant reduction for both maps would permit further enlargement.

For two poles, use the interval

```math
             I=\{r>0:\|X\|_r,\|Y\|_r\le1\},\qquad
             \left\|\sum a_i t^i\right\|_r=\max_i |a_i|r^i.
```

It is empty, a singleton or a compact interval by convexity and both pole orders. Around each point $z_0\in\mathcal B$ of modulus $r\notin I$, take the analogous largest disk of radius $R<r$. It exists because, by factoring after clearing monomial denominators, the disk norms tend to the displayed radius norms as $R\uparrow r$: $|t-a|$ has disk norm $\max(R,|z_0-a|)$, tending to $\max(r,|a|)$. The disjointness and nonconstant-reduction assertions are unchanged. The remaining circles, where $r\in I$, are handled in Section 7.

## 5. Disks with one nonconstant reduction

### An interpolation identity

We use the following elementary interpolation pair over $\mathbf F_p$.

For $d<p$ and an integer $0\le e\le d-2$ with $d+e+1<p$ put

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

Indeed expand the differences and regroup by $u=i+s$ for shift $s$. The undifferenced product vanishes at $0,\ldots,j-1$ and $d,\ldots,d+j-1$; on $j\le u<d$ the inner sum of $(u-s)^a$ with the signed binomial coefficients vanishes for $a<j$ and equals $(-1)^j j!$ for $a=j$. Then use $\binom{u-d}j=(-1)^j\binom{d+j-1-u}j$ and Vandermonde. Thus $\deg B_j=d-1-j$ by expanding $B_j/F_d$ at infinity; its leading coefficient is the displayed nonzero moment. Moreover $B_j(i)=P_j(i)F'_d(i)$. In particular

```math
                 P_e B_{e+1}-P_{e+1} B_e
```

is a nonzero scalar multiple of $F_d$ even after reduction, since the second product has degree $d$ with nonzero leading coefficient, the first degree $d-2$, and all $d$ marks are roots.

### The local bound

Apply these formulas in characteristic zero before reducing when needed. On a disk from Section 4 with just one nonconstant reduction, call that map $S$, with $d$ marks and reduction degree $a>0$. All the marked points of the other map have one label there, since $p>L$ and the reduction is constant. Subtract that label and divide by a scalar of norm equal to the norm of the difference, denoting the resulting map by $T$ and its reduction degree by $b>0$. Both maps have norm one. Write $u$ for the number of common odd points on this disk, and put

```math
              da=u+2q,\qquad b=u+2r.
```

These follow by counting the marked points, including the $a$ points with multiplicity above each of the $d$ marks. For the derivative zero counts $C_S,C_T$ there, $q\le C_S,\ r\le C_T$.

Take $e=w_d-1$ in the interpolation pair and use the two differential coefficients in the unit-disk parameter

```math
              F_d(S)P_i(S)T'-B_i(S)T S',\qquad i=e,e+1 .
```

Both have at least $2u+q+r$ zeros counted with multiplicity on the disk, unless identically zero. At a common odd point of orders $v,v'$ the local order is at least $v+v'-1$, which suffices for $2+\lfloor v/2\rfloor+\lfloor v'/2\rfloor$ except when $v=v'=1$; then the first terms cancel by $B_i(k)=P_i(k)F'_d(k)$. At a common even point the order $v+v'-1$ suffices for $(v+v')/2$, and at a singly marked point a positive even order $v$ contributes $v-1\ge v/2$.

Divide both expressions by a scalar of norm $\max(\|S'\|,\|T'\|)$. At least one normalized derivative is nonzero after reduction. By the determinant in the interpolation formula at least one differential coefficient survives: the matrix on the two reduced derivatives has determinant a nonzero constant times $F_d(\bar S)^2\bar T$. The degree of that surviving reduction is at most

```math
              \max((d+i)a+C_T,\ (d-1-i)a+b+C_S).
```

Each derivative surviving in it has the degree given by its own critical count. The lower bound on zero count therefore implies either

```math
       \left(1-\frac{i}{d}\right)u
          \le (1+2i/d)q+C_T-r,
 \quad\text{or}\quad
       \frac{i+1}{d}u
          \le (1-2(i+1)/d)q+C_S+r .
```

Since $2(i+1)\le d$, both bounds allow $q\le C_S$ on the right. Together with $r\le C_T$ and $i=w_d-1,w_d$ they give $u\le A_d C_S+B_d C_T$. Sum over the disjoint disks with one nonconstant reduction. By Riemann–Hurwitz the total derivative counts for $X,Y$ are at most $m,n$ respectively. Their contributions to the number of common odd points are therefore bounded above by

```math
           \max(A_h,B_L)m+\max(A_L,B_h)n\le BD.
```

## 6. Simultaneous nonconstant reductions

On a disk with both reductions nonconstant, remove the largest Frobenius powers from the two reduced polynomials to obtain separable polynomials $U,V$. We shall also use the same argument for Laurent reductions on a circle, with poles contained in $\{0,\infty\}$. The relation $F_h(U)F_L(V)=\square$ survives since $p$ is odd, all marks lie in the prime field, and before removing Frobenius the factors have norm one and the product is the reduction of a square. A rational square root here is polynomial, or Laurent polynomial in the two-pole case, and has norm one. Put $M=\deg U,N=\deg V,D'=\max(M,N),H=\max(hM,LN)$. A separable map of degree $M$ with at most two poles has total different exponent away from its poles at most $M$ by Riemann–Hurwitz, since the different exponent is at least the local degree minus one. There are at least $(h-2)M$ odd preimages of the $h$ marks of $U$; at most *one* can be a pole of $V$ that is not a pole of $U$, because the pole sets are nonempty subsets of the same two directions. The exchanged assertion also holds. Hence the common odd points with both map values finite have cardinality at least each of

```math
                   (h-2)D'-1,\qquad (1-2/h)H-1 .          \tag{2}
```

Write $\alpha_i,\beta_i$ for the pole orders of $U,V$ in directions $i=0,\infty$, zero if regular. Set

```math
         R=\sum_i\max(\alpha_i,\beta_i),\qquad
         R_*=\sum_i\max(h\alpha_i,L\beta_i).
```

For disks they equal $D',H$; Section 7 justifies, for the only other cases requiring this argument,

```math
           R\le(1+2/\lambda)D',\qquad
           R_*\le(1+2/\lambda)H,\qquad \lambda>\max(3,\lambda_0).
                                                               \tag{3}
```

For disks just read $2/\lambda=0$.

### The interpolation test

With $e=j,d=h$ use

```math
            F_h(U)P_i(U)dV+B_i(U)(V^p-V)dU,\qquad i=j,j+1.
```

The determinant from Section 5 and separability imply that one is nonzero. Every common finite odd point is a zero of order at least two, as before, since the derivative of $V^p-V$ is $-dV$. Poles occur only at $0,\infty$ and at each such place the order is at most

```math
     \max((h+i)\alpha+\beta,\ (h-i)\alpha+p\beta)+1
              \le k\max(h\alpha,L\beta)+1 .
```

Total zeros of a nonzero rational differential on the projective line are its total poles minus two. Thus there are at most $kR_*$ zeros. But by (2) there are at least $(2-6/h)H$ zeros, impossible by (3) and the choice of $\lambda_0$. Consequently there is no such simultaneous reduction.

### The affine test

The differential $W=(V^p-V)dU-(U^p-U)dV$ vanishes at least twice at each common finite odd point. Its zero count if nonzero is at most $(p+1)R$, but (2) gives at least $(2h-6)D'$ zeros. This is impossible by (3) and $\lambda_0$. Hence $W=0$.

Differentiating $(V^p-V)/(U^p-U)=dV/dU$ by the quotient rule shows the derivative of the ratio vanishes. Thus

```math
                  V=aU+b=a^pU+b^p,\qquad dV=a^p dU
```

for rational functions $a,b$: over $\overline{\mathbf F}_p$, functions with zero derivative are $p$th powers; write $dV/dU=a^p$ and $V-a^pU=b^p$. Then $W=0$ implies $V^p=a^p U^p+b^p$, so the first representation follows by taking a $p$th root. Suppose $a,b$ are not both constant. For any prime-field $i,j$ the relation $ia+b=j$ is not an identity, since it would give $V-j=a(U-i)=a^p(U-i)$ and force constants. The rational degree of $ia+b$ is at most $2D'/p$, by

```math
             (ia+b)^p=(V\,dU+(i-U)dV)/dU.
```

Indeed representing differentials by their coefficients relative to $dt/t$ does not enlarge Laurent exponent intervals, so numerator and denominator have exponents in $[-(\alpha_0+\beta_0),\alpha_\infty+\beta_\infty]$. Some $ia+b$ is nonconstant, so $D'\ge p/2$.

Relabel the maps for this counting paragraph so that the first has degree $D'$ and call its number of missing prime-field marks $J_1\in\{P,Q\}$, the second $J_2$. The same identities hold after swapping since the affine transformation is invertible, and nonconstancy persists. Of the $J_1D'$ preimages of missing first values counted with multiplicity, at least $(J_1-2)D'$ are simple: each nonsimple preimage of order $e$ uses $e-1\ge e/2$ units of the different. At most one is a pole of the other map. Elsewhere $a,b$ are regular at such a point by the differential ratio and the second representation; the second value is in the prime field by $W=0$. If that value is a mark then its order must be even by the square relation, and $dV=a^p dU$ has positive vanishing order divisible by $p$ there. This uses at least $p$ units of the second map's different away from poles, of total at most $D'$. All remaining points solve $ia+b=j$ with $i,j$ missing marks. Thus

```math
     (J_1-2)D'-1-D'/p\le J_1J_2(2D'/p).
```

This is impossible since $J_1\ge Q$, $J_1J_2=PQ$, $D'\ge p/2$ and $Q(1-2P/p)>2+5/p$. We conclude $V=aU+b$ with $a\ne0$ and $a,b$ in the prime field, using both representations.

Compare the two transported sets of marked values. Every element of their symmetric difference requires all local degrees in its fiber even, costing at least half the common degree in ramification away from poles. Thus the difference has at most two elements. If $L>h+2$ we are done. Otherwise, when $L=h$ at most one of the shorter marks misses, while for $L=h+1,h+2$ none misses. If $d$ is the circular step size $\min(a,p-a)$ (use the integer representative), then $\min(d,L,p-L)$ is the number of residues leaving the longer interval on that step, by direct intersection of two circular intervals. At least $h-3$ adjacent pairs from the first interval map to pairs in the second for $L=h$, and $h-1$ otherwise. Hence $\min(d,L,p-L)\le3$, and $d\le3$ by $Q\ge6$. Matched indices are separated successively by at most two, so a step of size at most $2d$ cannot jump the complement of length $Q$: this would take a step of at least $Q+1$. Thus $d(h-2)\le L-1$ and $d=1$.

At each original common odd point on this disk or circle the two integer labels reduce to the corresponding labels on $U,V$, even after Frobenius removal. Denominators are units on the disk after normalization; on the circle the parameter reduces away from zero and infinity. Consequently an exact integer equality holds, $Y=X+c$ or $Y=h-1-X+c$, with $c=-1,0,1$ if $L=h$, and $0\le c\le L-h$ otherwise, since the matched indices do not wrap. Each of these at most six equations holds at no more than $D$ parameter points by the common proportional pole orders. None holds identically: negative slope contradicts the simultaneous positive limits and positive slope gives overlapping blocks. The total contribution over *all* affine disks and circles is at most $A_0 D$.

## 7. Counting on the remaining circles

For a nondegenerate interval $I$ the two reductions are constant in its interior: a nonconstant monomial has strictly monotone norm. Throughout that interior at most one integer label of $X$ can occur on $\mathcal B$, since $p>L$ and the residue of the constant coefficient is fixed. This accounts for at most $D$ points. At each endpoint a constant reduction of one map similarly costs at most $D$. If both are nonconstant they are polynomials in the same coordinate, $t/c$ or $c/t$, with $|c|$ the radius, since terms in the opposite direction are strictly smaller by the interior bound. Then Section 6 applies with $R=D',R_*=H$. Thus at most $3D$ points in this case are not handled by Section 6.

For a singleton interval a constant reduction costs at most $D$ again. When both are nonconstant, write $\lambda D$ for the number of points of $\mathcal B$ on this circle. We may discard it if $\lambda\le\max(3,\lambda_0)$. Otherwise scale to make the radius one, and write

```math
           \bar X=U^{p^a},\qquad \bar Y=V^{p^b},\qquad
           A=p^aM,\qquad B'=p^bN.
```

On the unit circle, the number of zeros of $F_h(X)$ with multiplicity is the number of zeros of $F_h(\bar X)$ away from $0,\infty$ with multiplicity, by factoring after clearing monomial denominators. This number differs from $\lambda D$ by at most $2D$ by the original critical count. At most $2A\le2D$ further multiplicities occur at $0,\infty$ in the reduction. Therefore

```math
         \lambda D\le hA,LB'\le(\lambda+4)D.
```

Since all common odd points with both map values finite are counted among the $hM$ and $LN$ preimages, (2) gives $\min(hM,LN)\ge(1-3/h)H$. Hence both $p^{a-b}$ and its reciprocal are at most $(1+4/\lambda)/(1-3/h)<3$, so $a=b$. Put $z_0=p^a$.

Set $a_i=h z_0\alpha_i,\ b_i=L z_0\beta_i$ for $i=0,\infty$. On each corresponding side $S_i$ of the unit circle, excluding poles, the marked multiplicities of $X,Y$ respectively are

```math
         hm/2-a_i+e_i,\qquad Ln/2-b_i+f_i
```

with $e_i,f_i$ nonnegative, and $e_i=0$ if $a_i>0$, $f_i=0$ if $b_i>0$. Indeed, clearing $t^{-hm/2}$, the number of roots in the open disk is the order at zero of the reduced polynomial, equal to $hm/2+\operatorname{ord}_0 F_h(\bar X)$. The latter order is $-a_0$ at a pole of $\bar X$, or a nonnegative integer at a finite value. Use $1/t$ for the other side. These formulas also hold when the two reductions have different pole sets.

If $b_i>a_i$, we have

```math
       b_i-a_i\le (Ln-hm)/2+\Delta(S_i)
           =(\Delta(S_i)-\Delta(S_i^c))/2\le m+n\le2D
```

by (1), since $f_i=0$. The reverse inequality follows on exchanging coordinates. Therefore $z_0 R_*\le z_0 H+2D$: if the same coordinate dominates in both directions there is no error, otherwise add the excess in a single direction. Moreover if $\beta_i>\alpha_i$ then $Lz_0(\beta_i-\alpha_i)\le b_i-a_i\le2D$ since $h\le L$. Hence $R\le D'+2D/(L z_0)$, again adding just one excess unless the same coordinate dominates both directions. As $Lz_0D'\ge z_0H\ge\lambda D$, both bounds (3) follow.

### Conclusion of Proposition 2

The disks with one nonconstant reduction account for at most $BD$ points; discarded circles for at most $\max(3,\lambda_0)D$; and all other loci contribute at most $A_0D$ in the affine test or zero in the interpolation test. This contradicts $|\mathcal B|\ge(h-2)D$ under (A) or (I). No bound on $m,n$ and no good reduction assumption was used. □

## 8. Choice of parameters

All decimal numbers in these checks are terminating rational numbers. The script in the appendix certifies the full triangle $35\le h\le L<600$ by exhibiting a prime and the integer parameters of (A) or (I). No monotonicity within the triangle is assumed.

For $L\ge600$ and $5L<7h$ we have $h\ge429$. Take $1.5h<p<1.8h$ by Nagura's theorem [3], and $w_d=\lfloor d/16\rfloor$. Here $Q>0.1h>d/16$, $w_d\ge d/17$, so $B\le64$. Also $Q(1-2P/p)>h/90>2+5/p$, $Q\ge6$, and

```math
     \lambda_0 < \frac{2(1.8h+1)}{0.2h-7}<20,\qquad
           64+20+6<h-2 .
```

Thus (A) applies.

For $L\ge600$ and $5L\ge7h$ choose $1.225L<p\le1.265L$. For existence use $x=1.225L\ge735$. The sieve in the appendix checks the interval $(x,(253/245)x]$ through four million by testing all integer floors of $x$. Above four million Dusart [2, Proposition 6.8] gives the narrower upper factor $1+1/(25\log^2 x)$.

Take $w_h$ nearest to $0.4h$, $w_L=\lfloor0.22L\rfloor$. Then $0.385\le w_h/h\le0.415$ and $0.218\le w_L/L\le0.22$. The admissibility conditions in Section 3 are immediate, and

```math
\begin{aligned}B&\le \max(3/0.585-2,2/0.385-2,1/0.218)
    \\ &\quad+\max(3/0.78-2,2/0.218-2,1/0.385)<11.8.\end{aligned}
```

Choose $j=\lfloor1.265h/2\rfloor$, so $h+j+1<1.715h\le1.225L<p$ and

```math
       k\le1+1.265/2+1/h+1/L <1.663,\qquad
       \lambda_0<\frac{2\cdot1.663}{2-6/35-1.663}<20.1 .
```

Thus (I) applies since $11.8+20.1<33\le h-2$. This completes the proof of Theorem 1. □

## A. Verification of the finite inequalities

The Python script `verify.py` checks the $565\cdot566/2=159\,895$ pairs in the triangle and the prime intervals from Section 8. At every test, $p$ is the least prime above the integer $x$. Integer floors suffice, since $p>\lfloor x\rfloor$ implies $p>x$ for real $x$. The final output is `failed: []`.

[Download the verification script](verify.py).

**Acknowledgment.** OpenAI Dot developed the proof and assisted with verification and writing.

## References

1. M. Bauer and M. A. Bennett. [On a question of Erdős and Graham](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf#page=6). L'Enseignement Mathématique (2) 53 (2007), 259–264.
2. P. Dusart. [Estimates of some functions over primes without R.H.](https://arxiv.org/pdf/1002.0442#page=8) arXiv:1002.0442 (2010), Proposition 6.8.
3. J. Nagura. [On the interval containing at least one prime number](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_article/-char/en). Proc. Japan Acad. 28 (1952), 177–181.
4. OpenAI. [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). Preprint, 11 December 2026, Theorem A, commit 0a7d702.
5. C. L. Siegel. *Über einige Anwendungen diophantischer Approximationen*. Abh. Preuss. Akad. Wiss., Phys.-Math. Kl. (1929), no. 1.
