# Decidability of the ABCD-Z Problem for Two-by-Two Algebraic Matrices

**Alexey Kravatskiy**  
[OpenSmallProblems](https://opensmallproblems.github.io/) · 14 December 2026

## Abstract

We give a decision algorithm for the equation $A^i B^m C^n D^j=0$ over the algebraic numbers in dimension two. Bell, Potapov and Semukhin treated upper-triangular rational matrices and pointed to an obstacle in the general case: an equation with four $S$-units. Here the four terms are scalar multiples of $xy,x,y,1$. Factoring a shifted product reduces this case to the classical two-variable unit equation. A separate Galois argument handles a Jordan block paired with a diagonalizable matrix.

## 1. The fixed-order problem

Given four matrices, one may take any nonnegative power of each, but must multiply the four powers in the prescribed order. Bell, Potapov and Semukhin call this the ABCD-Z problem. They prove decidability for upper-triangular rational matrices of size two and discuss the obstruction to removing triangularity [1, p. 3 and Theorem 22].

**Theorem 1.** There is an algorithm that, given $A,B,C,D\in M_2(\overline{\mathbb{Q}})$, decides whether there exist $i,m,n,j\in\mathbb{Z}_{\ge0}$ such that

$$
A^iB^mC^nD^j=0.
$$

It returns such a quadruple when one exists. We use $M^0=I$ even for a singular matrix $M$.

This includes the arbitrary rational case in [1]. The fixed order matters: unrestricted mortality allows words of arbitrary length and order in a set of generators [3].

For the arithmetic input, choose a finite Galois extension $L/\mathbb{Q}$ containing all entries and the eigenvalues. A nonzero element of $L$ is an $S$-unit if its valuation is zero at every finite place outside $S$. We take $S$ finite, containing the infinite places. Whenever finitely many nonzero algebraic numbers must be $S$-units, we add the prime divisors of their principal fractional ideals. We use only the classical effective unit equation [2, Theorem 1]:

$$
X+Y=1,\qquad X,Y\in\mathcal{O}_{L,S}^{\times}.
$$

The theorem bounds both heights effectively. Since degrees are bounded by $[L:\mathbb{Q}]$, one can enumerate the finitely many possibilities by bounding the coefficients of the primitive minimal polynomials, then test membership in $L$, the valuations and the equation.

We also use the following elementary algorithmic consequences of number-field arithmetic. For $\alpha,\beta,t\in L^\times$, the equation $\alpha^m\beta^n=t$ is an effective system of integer linear equations and congruences. Indeed, express the three elements in generators for the free and torsion parts of an $S$-unit group containing them. One can compute this group by ordinary unit and class group algorithms: the allowed exponent vectors of primes in $S$ are the kernel of the map to the ideal class group; principal generators for a basis of that kernel supplement the ordinary units. Coordinates can even be found by enumeration. Thus we can intersect any finite collection of such constraints and lower bounds on $m,n$ by integer linear arithmetic. In particular, for a non-torsion $\alpha$ we can find the unique possible $m$ with $\alpha^m=t$ or certify that none exists. Torsion gives residue classes instead.

## 2. Reduction to two variables

**Lemma 2.** For each $m,n$, some $i,j$ work if and only if $A^2B^mC^nD^2=0$. Unless an affirmative answer is already known, the problem splits into finitely many systems of the form

$$
a_\ell xy+b_\ell x+c_\ell y+d_\ell=0,\qquad a_\ell,b_\ell,c_\ell,d_\ell\in L.
$$

Here $x$ is a fixed constant, $m$, or $\alpha^m$ for non-torsion $\alpha\in L^\times$; the same alternatives apply to $y$ with $n$ in place of $m$. Each index ranges over a singleton, a residue class with a lower bound, or all integers above a lower bound.

*Proof.* Increasing either exterior exponent preserves a zero product. Once both are at least two, the condition is precisely

$$
B^m C^n(\operatorname{im} D^2)\subseteq \ker A^2,
$$

since the images and kernels have stabilized in dimension two. If any of the four matrices is nilpotent, its square is zero, which already gives a witness.

Separate $m=0$ and $n=0$ from the positive ranges. At zero the corresponding matrix power is fixed. For $m\ge1$, a diagonalizable $B$ with distinct nonzero eigenvalues $\lambda,\mu$ has $B^m=\mu^m(P_\mu+(\lambda/\mu)^m P_\lambda)$, using the spectral projections. A zero eigenvalue contributes nothing for $m\ge1$; with only one nonzero eigenvalue, a diagonalizable power is a nonzero scalar times a fixed projection. This includes scalar matrices. If $B$ is not diagonalizable, its repeated eigenvalue $\lambda$ is nonzero and

$$
B^m=\lambda^m(I+mN),\qquad N=B/\lambda-I,\qquad N^2=0.
$$

The same formulas apply to $C$. Drop the nonzero scalar factors. For a torsion eigenvalue ratio separate its finitely many residue classes, fixing its power on each. The two remaining matrix factors are affine in $x$ and $y$, respectively. Their product between $A^2$ and $D^2$ gives the asserted system. □

Whenever one variable is fixed, the equations are affine in the other. They are inconsistent, vacuous, or force a single value, whose admissibility is decidable by the preceding arithmetic. Consequently, a finite list of possible values of either variable suffices, even when there are infinitely many possible exponents.

## 3. The four-term equation

**Lemma 3.** Suppose that $x=\alpha^m$ and $y=\beta^n$ in Lemma 2. Then the simultaneous equations are decidable by classical two-variable unit equations and integer linear arithmetic.

*Proof.* Consider one nonzero polynomial $P=axy+bx+cy+d$ and put $\Delta=bc-ad$. If $\Delta=0$, the coefficient matrix has rank one and $P$ is a product of an affine polynomial in $x$ and one in $y$. Either factor must vanish; each nonconstant factor fixes one variable, and a nonzero constant factor cannot vanish.

Suppose $\Delta\ne0$. Choose $S$ so that $\alpha,\beta,\Delta$ and all nonzero coefficients are $S$-units. When $a\ne0$, we have

$$
P=0\quad\Longleftrightarrow\quad
 (ax+c)(ay+b)=\Delta .
$$

Both factors are $S$-integers and the product is an $S$-unit, so each factor is an $S$-unit. If $c\ne0$ then

$$
\frac{ax+c}{c}+\frac{-ax}{c}=1
$$

gives a finite effective list of $x$. If $b\ne0$ the other factor gives a list of $y$ in the same way. If $b=c=0$ we retain just $xy=-d/a$.

When $a=0$, both $b,c$ are nonzero. For $d\ne0$ the equation $(-b/d)x+(-c/d)y=1$ again gives a finite list. For $d=0$ it is $x/y=-c/b$. Thus either one equation restricts a variable to a finite list, or all nontrivial equations are multiplicative constraints on $m,n$. In the first case we check the entire system for each candidate, and in the second we intersect all constraints before testing feasibility. □

## 4. One Jordan block

The remaining arithmetic question is whether an affine function of one algebraic power can take a specified kind of integer value.

**Lemma 4.** Let $u,\delta\in L^\times$, $v\in L$, and assume $\delta$ is not a root of unity. Given nonnegative integers $m_0,n_0$, one can decide whether

$$
n=u\delta^m+v,\qquad m,n\in\mathbb{Z},\qquad m\ge m_0,\qquad n\ge n_0.
$$

*Proof.* Let $w$ be the order of the group of roots of unity in $L$ and put $M=2w$. On $m=Mk+r$, $0\le r<M$, set $U=u\delta^r$ and $R=\delta^M$. For any $\sigma\in\operatorname{Gal}(L/\mathbb{Q})$, rationality requires

$$
\sigma(U)\sigma(R)^k-U R^k+\sigma(v)-v=0.
$$

Combine equal bases and remove zero coefficients. No two remaining bases have a torsion quotient: $R$ and $\sigma(R)$ are non-torsion, and if $\sigma(R)/R$ is torsion then so is $\sigma(\delta)/\delta$, whose order divides $w$. Thus $\sigma(R)=R$ in that case.

If even one such equation is not an identity, it gives only finitely many effective candidates. A single term cannot vanish; two terms prescribe a power of a non-torsion quotient. With three terms divide by the negative of the third. The other two ratios are $S$-units for a fixed $S$ containing the supports of the coefficients and bases. The unit equation lists their values, and a non-torsion quotient recovers at most one $k$ for each value. Test the original equation and both lower bounds on this list.

Otherwise every equation is an identity. Since $U\ne0$ and $R\ne1$, equality of the bases and their coefficients implies that $R,U,v$ are fixed by the whole Galois group, hence rational. Moreover $\delta^w$ is real: complex conjugation fixes $R$, so $\overline{\delta}/\delta$ is a root of unity in $L$. Thus $R=(\delta^w)^2>0$.

If a rational prime $p$ divides the denominator of $R$, then

$$
\nu_p(U)+k\nu_p(R)<\min\{0,\nu_p(v)\}
$$

for every sufficiently large $k$, with an explicit threshold and $\nu_p(0)=+\infty$. Such $k$ cannot give an integer. Otherwise $R$ is an integer at least two. Write $U=P/Q$, $v=T/Q$ with $P,T,Q\in\mathbb{Z}$ and $Q>0$. Integrality is the congruence $P R^k+T\equiv0\pmod Q$. Successive powers modulo $Q$ are eventually periodic, with both prefix and period computable by iteration. The inequality $U R^k+v\ge n_0$ holds on an effectively determined initial or final interval by strict monotonicity and divergence to one of the two infinities. Intersect these conditions with $Mk+r\ge m_0$ and $k\ge0$. □

**Lemma 5.** The systems of Lemma 2 with $x=\alpha^m$ and $y=n$ are decidable.

*Proof.* Ignore zero polynomials. As before, an equation with $\Delta=0$ splits into two one-variable alternatives. Otherwise choose one equation with $\Delta\ne0$, written as

$$
(ax+c)n=-(bx+d).
$$

The denominator $ax+c$ cannot vanish at a solution, since then $bx+d$ would vanish too, contrary to $\Delta\ne0$. If $ac\ne0$, the identity $(ax+c)(an+b)=\Delta$ makes $ax+c$ an $S$-unit. Indeed a single $S$ containing the supports of $\alpha,\Delta$ and the nonzero coefficients works for every $n$: an ordinary integer $n$ is integral at every finite place. The unit equation in Lemma 3 therefore lists the possible $x$.

If $a=0$, then $n=-(b/c)x-d/c$; if $c=0$, then $n=-b/a-(d/a)x^{-1}$. In either case the coefficient of the nonconstant monomial is nonzero. Substitute in every other equation and clear $x^{-1}$ if necessary. Any nonzero polynomial so obtained has degree at most two, giving finitely many possible $x$ to check. If all are identically zero, Lemma 4 applies with $\delta=\alpha$ or $\alpha^{-1}$. Both indices in this branch are on their full positive ranges. □

## 5. Two Jordan blocks and conclusion

*Proof of Theorem 1.* Apply Lemma 2. Constant variables, two powers and one power paired with an integer have been treated, interchanging the variables in Lemma 5 if necessary. For $x=m,y=n$, expand each coefficient in a rational basis of $L$ and clear denominators. The result is a simultaneous system of integer equations

$$
a mn+b m+c n+d=0.
$$

If all $a$ vanish this is integer linear arithmetic. Otherwise take a row with $a\ne0$ and write

$$
(an+b)(am+c)=bc-ad .
$$

For a nonzero right side enumerate its signed integer divisors, recover $m,n$, and check integrality, the ranges and every other row. A zero right side forces one of $an+b=0$ and $am+c=0$; each choice fixes one index and leaves only linear equations. This exhausts the cases. In every affirmative branch we can recover $m,n$ and take $i=j=2$. □

The decision procedure does not require the set of solutions to be semilinear, a limitation already noted in [1]. For example, take

$$
A=\begin{pmatrix}1&-1\\0&0\end{pmatrix},\quad
 B=\begin{pmatrix}1&0\\0&2\end{pmatrix},\quad
 C=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
 D=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$

For $i=j=1$, the only possibly nonzero entry is $n-2^m$. The projection of this slice onto the $n$-axis is the set of powers of two, which is not ultimately periodic.

## AI usage

OpenAI Dot developed the reduction and drafted this note. The proof has not been formalized in Lean.

## References

1. P. C. Bell, I. Potapov and P. Semukhin, [On the mortality problem: from multiplicative matrix equations to linear recurrence sequences and beyond](https://semukhin.name/mortality.pdf), MFCS 2019, article 83 (full version, arXiv:1902.10188).

2. K. Győry and K. Yu, [Bounds for the solutions of S-unit equations and decomposable form equations](https://www.impan.pl/shop/publication/transaction/download/product/83173), Acta Arithmetica 123 (2006), 9–41.

3. T. Quartz, I. O. Shevchenko, H. De Sterck and J. Liu, [Mortality is undecidable for two-by-two integer matrices](https://arxiv.org/abs/2611.06562), preprint, arXiv:2611.06562 (2026).
