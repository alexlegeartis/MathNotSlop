# A Uniform Elliptic Zsigmondy Theorem over the Rationals

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

**Abstract.** For a nontorsion rational point on an elliptic curve in global minimal form, we give an absolute upper bound on the last index at which its denominator sequence can lack a primitive prime divisor. In fact the primitive primes occurring to exponent one have total logarithmic weight asymptotic to the second Jordan totient times the canonical height, uniformly in both the curve and the point. We deduce this from the truncated Vojta inequality by working on three fixed surfaces rather than applying the inequality to a varying elliptic curve.

## 1. The uniform question

Let $E/\mathbb Q$ have a global minimal integral Weierstrass equation with discriminant $\Delta$, and let $P\in E(\mathbb Q)$ have infinite order. Write

$$
 x(nP)=A_n/B_n^2,\qquad \gcd(A_n,B_n)=1,\quad B_n>0
$$

for $n\ge1$. A prime dividing $B_n$ is primitive if it divides no earlier $B_i$. Silverman's theorem gives a last possible exception for each pair $(E,P)$. Everest, McLaren and Ward [1] asked for uniformity and proved it for certain families. Streng [2, Ch. V, §1] states the uniform expectation explicitly. Ingram and Silverman [3] distinguish the size of the exceptional set, which they bound assuming $abc$, from its largest index, for which they give results on twists of a fixed curve. Ingram [4, Conjecture 2 and §7, Theorem 14 and Lemmas 15–16] used Vojta's conjecture for quadratic points on one elliptic curve to bound the last exception uniformly over its minimal quadratic twists. His argument measures denominators with multiplicity. Here the $j$-invariant also varies, and we count only first occurrences of exponent one.

Write $u=\widehat h_E(P)$, with canonical height normalized for the divisor $(O)$. Set

$$
 J_2(n)=n^2\prod_{\ell\mid n,\ \ell\ {\rm prime}}(1-\ell^{-2}),\qquad
 W_n=\sum_{\substack{p\nmid6\Delta,\ {\rm ord}(\overline P)=n\\ v_p(B_n)=1}}\log p .
$$

The order is in $E(\mathbb F_p)$. At these primes the reduction map is a homomorphism, and $nP$ reduces to $O$ exactly when $p\mid B_n$. Thus the primes in $W_n$ are primitive.

**Theorem 1.** Assume [5, Theorem A]. Uniformly over the above curves and points,

$$
 W_n=(1+o(1))J_2(n)u\qquad(n\to\infty).
$$

In particular there is an absolute $N$ such that for every $n>N$ the term $B_n$ has a primitive prime divisor occurring to exponent one.

**Corollary 2.** The product of terms at any finite nonempty set of distinct indices with largest index exceeding $N$ is not a perfect power.

*Proof.* A prime counted at the largest index occurs exactly once in the product. $\square$

This includes single terms, for which the varying-exponent question is discussed by Nowroozi and Siksek [6]. For a fixed curve, Kühn and Müller [7, Theorem 1.1 and Corollary 1.4] already derived strong bounds on the powerful part of a denominator from uniform $abc$. What matters here is controlling the error as the curve varies. Streng [2, Ch. V, §2 and Ch. VI, Proposition 6.8] obtains the same main term $J_2(n)u$ for the logarithm of the full primitive part of a fixed sequence, with error $O_{E,P,\epsilon}(n^\epsilon)$. That estimate counts every primitive prime with its full multiplicity. Our error is weaker in $n$, but uniform in $E,P$, and we retain only good primes $p>3$ with exponent one.

## 2. Controlling the model by the point

Use the usual integral invariants $b_2,c_4,c_6$ of the minimal equation and pass to

$$
 Y^2=X^3+aX+b,\qquad X=36x+3b_2,\quad
 a=-27c_4,\quad b=-54c_6.
$$

Here $Y=108(2y+a_1x+a_3)$ in terms of the original Weierstrass coefficients. The discriminant is $6^{12}\Delta$. Write $h$ for logarithmic Weil height and put $H=1+\log\max(1,|a|,|b|)$.

**Lemma 3.** There is an absolute constant with $H\ll u$. Also for every nontorsion $Q\in E(\mathbb Q)$,

$$
 h(X(Q))=2\widehat h_E(Q)+O(H),\qquad
 \log B(Q)\le \tfrac12h(X(Q))+\log 6 ,
$$

where $B(Q)^2$ is the reduced denominator of $x(Q)$.

*Proof.* Theorem A on the projective line with $0,1,\infty$ and degree bound one gives the ordinary $abc$ estimate over $\mathbb Q$: the exceptional set is finite. For clarity we derive the weak Szpiro inequality we need. Put $M=\max(|c_4|^3,|c_6|^2)$ and $g=\gcd(c_4^3,c_6^2)>0$. Since $c_4^3-c_6^2=1728\Delta$, only primes dividing $6\Delta$ divide $g$. For $p\ge5$, $v_p(g)\ge12$ would allow division of $a,b$ by $p^4,p^6$ respectively, violating minimality. For $p=2,3$, $v_p(g)\ge24$ would likewise allow division by $p^8,p^{12}$, lowering the discriminant valuation below the minimal one even after the initial scaling by $6$. Hence $\log g\ll 1+\log\operatorname{rad}|\Delta|$.

If either invariant is zero then $M=g$. Otherwise apply $abc$ to the identity divided by $g$, with a fixed $0<\eta<1/5$. We obtain

$$
 \log M\le\log g+(1+\eta)\left(\tfrac56\log M+
 \log\operatorname{rad}|\Delta|\right)+O(1).
$$

Thus $H+\log|\Delta|\ll1+\log\operatorname{rad}|\Delta|$. Let $F$ denote the conductor. Its prime divisors are exactly those of $|\Delta|$. Thus if $|\Delta|>1$, then $F\ge2$ and $\sigma=\log|\Delta|/\log F$ is bounded. Hindry and Silverman [8, Theorem 0.2 and §§1–2] (see also [9]) give an explicit positive multiple of their curve height as a lower bound for $u$, with the factor bounded away from zero for bounded $\sigma$. Their curve height is at least $\tfrac1{12}\log|\Delta|$. Hence $H\ll\log|\Delta|\ll u$. For $|\Delta|=1$, $H$ is bounded, and the same conclusion follows by the finite enumeration below.

For the height comparison, duplication on $X$ is given by

$$
 z\longmapsto\frac{z^4-2az^2-8bz+a^2}{4(z^3+az+b)} .
$$

The two degree-four homogeneous forms are coprime: at a finite root of the denominator the numerator is $(3z^2+a)^2\ne0$, and at infinity it is nonzero. Hence $h(X(2Q))=4h(X(Q))+O(H)$. Indeed evaluation bounds the height from above, and the resultant identities expressing the resultant times each seventh power of a coordinate as a combination of these forms give the reverse estimate: the coefficient minors and resultant have logarithmic size $O(H)$, and the common divisor at coprime integral arguments divides the resultant. Telescoping gives the first formula, with $\widehat h_E(Q)=\tfrac12\lim_k 4^{-k}h(X(2^kQ))$ and $X(O)=\infty$ of height zero. This comparison holds also for torsion. The denominator of $36x+3b_2$ is at least $B(Q)^2/36$, giving the second.

For bounded $H$ take a computable common bound $D_0$ on $|h(X(Q))-2\widehat h_E(Q)|$ from these resultant estimates. On the finitely many short models, enumerate all finite rational points with absolute numerator and denominator of $X$ at most an integer greater than $\exp(D_0+2)$. Let $M_0$ be their total number. Every nonzero torsion point and all its nonzero multiples occur in the list, so torsion is decidable by checking orders through $M_0+1$. For nontorsion $P$, at least one of $P,\ldots,(M_0+1)P$ is outside the list, giving $u>1/(M_0+1)^2$. $\square$

## 3. Three fixed surfaces

**Lemma 4.** For every $\epsilon>0$ and every nontorsion rational point $Q$,

$$
 R(Q):=\sum_{\substack{p\nmid6\Delta\\p\mid B(Q)}}\log p
 \ \ge\ (1-\epsilon)\widehat h_E(Q)-C_\epsilon H ,
$$

with $C_\epsilon$ independent of $E,Q$.

*Proof.* Choose a scale $t$, parameter $\lambda$, and polynomial $U$ as follows:

$$
 (t,\lambda,U(z))=
 \begin{cases}
 (a/b,a^3/b^2,z+1), & ab\ne0,\\
 (1,a,z), & b=0,\\
 (1,b,1), & a=0 .
 \end{cases}
$$

In all three cases $z=tX(Q)$ satisfies $f_\lambda(z):=z^3+\lambda U(z)=t^3Y(Q)^2\ne0$, and $h(t)+h(\lambda)\ll H$. The cubic is separable, being a rescaling of the nonsingular model cubic.

On $S=\mathbb P^1_z\times\mathbb P^1_\lambda$ let $D$ be the reduced union of $z=\infty$ and the closure of $f_\lambda(z)=0$. For $U=z+1$ or $1$ the closure is the graph of the morphism $z\mapsto-z^3/U(z)$. For $U=z$ it consists of $z=0$ and the graph of $z\mapsto-z^2$. Each graph meets a constant-$z$ fiber transversely, and the two constant fibers are disjoint. Thus $D$ has normal crossings, of class $(4,1)$, and $K_S+D$ has class $(2,-1)$.

Let $N_D(z,\lambda)$ sum $\log p$ over the primes where reduction meets $D$ on the standard integral model with the indicated bihomogeneous equations, each prime counted once. Apply [5, Theorem A] over $\mathbb Q$ with degree bound one, only the archimedean place excluded, and ample bundle $\mathcal O(1,1)$. For any rational $0<\delta<1$ we obtain

$$
 (2-\delta)h(z)\le N_D(z,\lambda)+O_\delta(1+h(\lambda)). \tag{1}
$$

Here the estimate applies even on the exceptional set for the points under consideration. Indeed choose a nonzero polynomial in $z,\lambda$ vanishing on its affine part. Unless all coefficients in $z$ vanish after specialization, the usual root bound gives $h(z)\ll_\delta 1+h(\lambda)$: clear denominators and use the rational root theorem after removing powers of $z$ if necessary. There are only finitely many remaining rational $\lambda$. For each of them with separable cubic, apply Theorem A on $\mathbb P^1$ to the four distinct geometric points consisting of the roots and infinity. The log canonical degree is two, the count agrees up to finitely many primes, and the finite exceptional set costs a constant. This proves (1) throughout.

Discard from the count the primes dividing $6\Delta$ or the numerator or denominator of $t$ or $\lambda$. Their total logarithmic weight is $O(H)$. At every remaining prime a pole of $z$ is exactly a prime divisor of $B(Q)$. If $z$ is integral and meets the cubic, $v_p(f_\lambda(z))$ is positive and even because $t$ is a unit. The sum of $\log p$ over such primes is at most half the height of $f_\lambda(z)$. Therefore

$$
 N_D(z,\lambda)\le R(Q)+\tfrac12h(f_\lambda(z))+O(H)
 \le R(Q)+\tfrac32 h(z)+O(H).
$$

Subtracting in (1) and using $h(z)=2\widehat h_E(Q)+O(H)$ from Lemma 3 proves the claim by choosing $2\delta\le\epsilon$. $\square$

## 4. First appearances

*Proof of Theorem 1.* Put $R_n=R(nP)$ and let $V_n$ denote the sum defining $W_n$ without the condition $v_p(B_n)=1$. Lemmas 3 and 4 give

$$
 (1-\epsilon)n^2u-C_\epsilon u\le R_n\le\log B_n\le n^2u+C u .
$$

By the reduction criterion, $R_n=\sum_{d\mid n}V_d$. Möbius inversion and $\sum_{d\mid n} d^2\le\zeta(2)n^2$ yield

$$
 |V_n-J_2(n)u|\le \epsilon\zeta(2)n^2u+C'_\epsilon\tau(n)u ,
$$

where $\tau(n)$ is the number of divisors. Each prime omitted on passing from $V_n$ to $W_n$ contributes at least one extra copy of $\log p$ to $\log B_n-R_n$. Hence

$$
 0\le V_n-W_n\le \log B_n-R_n\le\epsilon n^2u+C''_\epsilon u .
$$

Since $J_2(n)\ge n^2/\zeta(2)$ and $\tau(n)\le n$, first letting $n$ tend to infinity and then letting $\epsilon$ tend to zero gives the uniform asymptotic. $\square$

**Effectivity.** Theorem A supplies equations for the exceptional sets and constants. In the application to $abc$, the exceptional rational points are enumerable. In Lemma 4 one computes the exceptional parameters by taking common roots of finitely many univariate polynomials. Coefficient heights bound the other roots, and the exceptional points on each remaining fiber are again enumerable. All comparisons of models here use explicit equations, so finite bad-prime sets can be enlarged effectively. Together with the explicit height estimate and finite enumeration in Lemma 3 this makes $N$ computable in principle: fix $\epsilon=1/20$ and use
$$
 W_n/u\ \ge\ \left(1/\zeta(2)-\epsilon(1+\zeta(2))\right)n^2-Cn
$$
with computable $C$ and a positive quadratic coefficient. We do not evaluate $N$ numerically.

## AI usage

OpenAI Dot developed the argument and assisted with checking and writing this note.

## References

1. G. Everest, G. McLaren and T. Ward. [Primitive divisors of elliptic divisibility sequences](https://arxiv.org/abs/math/0409540). J. Number Theory 118 (2006), 71–89. Preprint, 2004.

2. M. Streng. [Elliptic Divisibility Sequences with Complex Multiplication](https://pub.math.leidenuniv.nl/~strengtc/mthesis.pdf#page=48). Master’s thesis, Utrecht University, 2006, Chapter V, pp. 44–45; Chapter VI, Proposition 6.8, p. 74.

3. P. Ingram and J. H. Silverman. [Uniform estimates for primitive divisors in elliptic divisibility sequences](https://doi.org/10.1007/978-1-4614-1260-1_12). Number Theory, Analysis and Geometry, Springer, 2012, pp. 243–271. Online, 2011.

4. P. Ingram. [A quantitative primitive divisor result for points on elliptic curves](https://www.numdam.org/item/10.5802/jtnb.691.pdf#page=23). J. Théor. Nombres Bordeaux 21 (2009), 609–634.

5. OpenAI. [Vojta’s conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269). Preprint, 11 December 2026, Theorem A, commit 0a7d702.

6. M. Nowroozi and S. Siksek. [Perfect powers in elliptic divisibility sequences](https://doi.org/10.1112/blms.13135). Bull. London Math. Soc. 56 (2024), 3331–3345.

7. U. Kühn and J. S. Müller. [A height inequality for rational points on elliptic curves implied by the abc-conjecture](https://www.math.uni-hamburg.de/home/js.mueller/abc-elliptic.pdf). Preprint, 2013.

8. M. Hindry and J. H. Silverman. [The canonical height and integral points on elliptic curves](https://webusers.imj-prg.fr/~marc.hindry/MarcJoe.pdf#page=3). Invent. Math. 93 (1988), 419–450.

9. J. H. Silverman. [Lang’s height conjecture and Szpiro’s conjecture](https://arxiv.org/abs/0908.3895). Preprint, 2009.

