# A radical bound for common divisors and the Feit–Thompson conjecture for comparable primes

**Alexey Kravatskiy · 14 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

We bound the common divisor of $x-1$ and $y-1$ in terms of the sizes of $x,y$ and the product of the distinct primes dividing $xy$. The estimate holds outside an effectively computable finite list of multiplicatively independent integer pairs. Applied to $x=q^p$ and $y=p^q$, it shows that for any fixed $R>1$, only finitely many prime pairs $p<q\le Rp$ can violate the arithmetic Feit–Thompson conjecture. The proof uses the effective truncated Vojta inequality on a surface and on the normalizations of its exceptional curves. A function-field estimate of Corvaja and Zannier controls the multiplicity of each branch above $(1,1)$.

## 1. Common divisors of cyclotomic values

For distinct primes $p<q$ put
$$
 A=\Phi_p(q)=\frac{q^p-1}{q-1},\qquad B=\Phi_q(p)=\frac{p^q-1}{p-1}.
$$
Feit and Thompson [1] asked whether, for any two distinct primes, one of these numbers can divide the other. The conjecture says no. Coprimality would imply the conjecture but is false: Stephens [2] found that $112643$ divides both numbers for $(p,q)=(17,3313)$. Special cases include the twin-prime setting discussed in [3] and the congruence case $p=3$, $q\not\equiv 8\bmod 9$ in [4]. Here the two primes can vary independently within any fixed ratio.

**Theorem 1.** For rational $R>1$ and $0<\theta<1$ one can compute a finite list outside which all primes $p<q\le Rp$ satisfy
$$
 \gcd(A,B)\le q^{\theta(p-1)}<\min(A,B).
$$
In particular, any sequence of distinct counterexamples must have $q/p\to\infty$. The proportion of counterexamples among pairs $p<q\le X$ tends to zero as $X\to\infty$.

We use Theorem A of [8] as an external input throughout. The finite lists below are computable in the sense of that theorem. We neither evaluate a numerical cutoff nor exclude every exceptional pair. Even a finite calculation for each fixed $R$ would leave the range of unbounded $q/p$ open.

Write $\operatorname{rad}(n)=\prod_{\ell\mid n,\ \ell\ {\rm prime}}\ell$. Integers $x,y\ge2$ are multiplicatively independent if $x^iy^j=1$ with $i,j\in\mathbb Z$ implies $i=j=0$.

**Theorem 2.** Let $\alpha,\beta,\gamma$ be positive rational numbers with $\alpha\beta\gamma>2$. Outside an effectively computable finite list, all multiplicatively independent integers $x,y\ge2$ satisfy
$$
  \gcd(x-1,y-1)\le x^\alpha y^\beta\operatorname{rad}(xy)^\gamma.
  \tag{1}
$$

The distinction between a radical and the full prime-to-$S$ part matters here. Bugeaud, Corvaja and Zannier [5] studied powers of two fixed independent integers. Silverman's blowup argument [6] gives, under Vojta's conjecture, a bound involving the prime-to-$S$ part, away from an exceptional locus. Related estimates for almost $S$-units [7] also control valuations outside a fixed $S$. In our application the primes themselves vary. For a prime $q$ outside $S$, the prime-to-$S$ part of $q^p$ is $q^p$, whereas its radical is only $q$.

**Proof of Theorem 1.** Set $x=q^p$, $y=p^q$. These are independent, and
$$
  \gcd(A,B)\mid\gcd(q^p-1,p^q-1)
$$
because $A\mid q^p-1$ and $B\mid p^q-1$. In (1) take
$$
  \alpha=\frac{\theta}{4},\qquad \beta=\frac{\theta}{4R},
  \qquad \gamma=\frac{33R}{\theta^2}.
$$
The product is $33/16>2$. Since $\operatorname{rad}(xy)=pq$ and $q\le Rp$,
$$
  \log\gcd(A,B)\le\left(\frac{\theta p}{2}+\frac{66R}{\theta^2}\right)\log q
  \le\theta(p-1)\log q
$$
when $p\ge 2+132R/\theta^3$. Smaller $p$ give finitely many pairs in the specified range. Factoring $x,y$ recovers any pairs on the exceptional list of Theorem 2. Finally $A>q^{p-1}$ and $B>p^{q-1}>q^{p-1}$, since $\log t/(t-1)$ decreases for $t>1$. This rules out divisibility in either direction outside the list.

Fixing $R$ and taking $\theta=1/2$, the number of possible exceptions with $q\le X$ is at most $O_R(1)+\pi(X/R)\pi(X)$: the remaining pairs have $p<X/R$. Dividing by $\binom{\pi(X)}{2}$ and using the prime number theorem gives a limiting upper proportion at most $2/R$. Now let $R\to\infty$. $\square$

## 2. The surface and the exceptional curves

We recall the precise input we need from [8, Theorem A]. Let $V/\mathbb Q$ be smooth, projective and integral of positive dimension, $D$ a reduced divisor with geometric normal crossings, and $L$ a big line bundle. Choose heights by presenting each line bundle as a difference of two globally generated bundles with specified generating lists. For every rational $\eta>0$ and any prescribed integer $c$, one can compute a proper closed subset $Z\supset D$ such that
$$
 h_{K_V+D}(P)\le N^{(1)}_S(D,P)+\eta h_L(P)+c
 \quad(P\in V(\mathbb Q)\setminus Z).
 \tag{2}
$$
Here $S$ contains the infinite place and finitely many chosen primes. With a model fixed outside $S$, the counting term adds $\log\ell$ once for each prime $\ell\notin S$ where the reduction of $P$ meets $D$. This is the degree-one case over $\mathbb Q$, so the discriminant term vanishes.

For the rest of the proof write
$$
  H=\log x+\log y,\qquad U=\log\operatorname{rad}(xy),
  \qquad G=\log\gcd(x-1,y-1).
$$
We may assume $\alpha,\beta<1$, since otherwise (1) is trivial. In particular $\gamma>1$.

**Lemma 3.** There is a computable proper closed subset of the blowup $X$ of $\mathbb P^1\times\mathbb P^1$ at $(1,1)$ outside which the lifts of all integer pairs $x,y\ge2$ satisfy (1).

**Proof.** Write $\pi$ for the blowup, $E$ for its exceptional divisor, and $D$ for the pullback of the four coordinate lines at zero and infinity. The center is disjoint from these lines, so $D$ has simple normal crossings and $K_X+D\sim E$ by the canonical divisor formula. The line bundle $L=\pi^*\mathcal O(1,1)$ is big. Use the four Segre sections for $L$, giving $h_L=H$. For $L-E$ use the bihomogenizations of
$$
 x-1,\qquad y-1,\qquad (x-1)(y-1)
$$
divided after pullback by the exceptional section. These generate: before blowing up they have no common zero away from the center and the first two generate its ideal there. On the integer pairs the resulting difference height satisfies
$$
  h_E=H-\log\frac{(x-1)(y-1)}{\gcd(x-1,y-1)}\ge G.
  \tag{3}
$$
Indeed the product is the largest coordinate and the common divisor of the three is exactly $\gcd(x-1,y-1)$. For the blowup model over $\mathbb Z$, a boundary contact can occur only at primes dividing $xy$. Apply (2) with $\eta=\min(\alpha,\beta)$ and $c=0$ to get $G\le U+\eta H$. This implies (1). $\square$

Decompose $Z$ geometrically and discard $E$ and the boundary, which contain none of our lifts. Isolated points, singular points of curves and intersections of distinct curves give a computable finite list. An irreducible geometric component not defined over $\mathbb Q$ has each rational point on a distinct conjugate as well. Thus it suffices to consider the smooth projective normalization $\nu:C\to X$ of each remaining geometrically integral curve defined over $\mathbb Q$. Its nonsingular rational points lift uniquely to rational points of $C$.

Let $f,g$ be the two coordinates of $\pi\nu$, let $\Sigma$ be the reduced union of their zeros and poles, and set $T=\nu^*E$. Constant coordinates here are finite and nonzero. If $f^ig^j=a/b$ for integers $i,j$ not both zero and a nonzero constant, the constant lies in $\mathbb Q$; take coprime integers $a,b$. Such relations are detected by the integer kernel of the two principal divisors. For $a=b$ there is no independent pair on the curve. Otherwise each integer pair satisfies
$$
  \gcd(x-1,y-1)\mid |a-b|.
$$
Indeed after clearing negative powers both monomials are $1$ modulo this gcd. Any exceptions to (1) must therefore satisfy $x^\alpha y^\beta<|a-b|$, an effective finite range. This also treats a constant coordinate. In particular, independence of an individual pair was not used to infer independence of the functions modulo constants.

**Lemma 4.** Suppose $f,g$ are independent modulo constants. Write $d_f=\deg f$, $d_g=\deg g$, and $\chi=2g(C)-2+|\Sigma(\overline{\mathbb Q})|$. Then $\chi>0$ and
$$
 \deg T\le 3(2d_f d_g\chi)^{1/3}
 <\alpha d_f+\beta d_g+\gamma\chi.
 \tag{4}
$$

**Proof.** Both degrees are positive. The only possible failure of $\chi>0$ is a rational curve with two boundary points. Then both principal divisors are multiples of the difference of the two points, contrary to the hypothesis. Work over $\overline{\mathbb Q}$. The ideal of $(1,1)$ becomes $\mathcal O_X(-E)$ on the blowup. At a point $P$ of the normalization above the center, its pullback is generated by $f-1,g-1$ in a discrete valuation ring. Thus
$$
 \deg T=\sum_{P\notin\Sigma}
 \min\{\operatorname{ord}_P(f-1),\operatorname{ord}_P(g-1)\}.
$$
This counts each branch with its own multiplicity. Corvaja and Zannier [9, Theorem 1] bound precisely this sum on a smooth projective curve in characteristic zero for two nonconstant multiplicatively independent functions, taking the union of their zeros and poles as the boundary. Their bound is the first inequality in (4). The second follows from the arithmetic-geometric mean inequality and $\alpha\beta\gamma>2$. $\square$

## 3. From degrees to effective height bounds

We give the height comparison explicitly, since an unspecified bounded error would not justify a computable exceptional list.

**Lemma 5.** On a smooth projective geometrically integral curve over $\mathbb Q$, let $h_F$ be a rational linear combination of heights given by generating lists. If the corresponding rational divisor class $F$ has positive degree, one can compute an integer $B_0$ and a finite exceptional set such that $h_F\ge-B_0$ off that set.

**Proof.** Clear denominators and collect products of generating lists to write $rF=P-N$ and $rh_F=h_P-h_N$ exactly for some positive integer $r$. Tensor both bundles with a common very ample bundle and use all products with its embedding sections. The height difference is unchanged by the Segre formula, and the chosen generators of $P$ now give a closed immersion.

For all sufficiently large $t$ there is a nonzero rationally defined global section $s$ of $t(P-N)$ by Riemann–Roch. For each chosen generator $n_j$ of $N$, represent $s n_j^t$ by a homogeneous form of degree $t$ in the chosen generators of $P$. This is possible for large $t$ by Serre vanishing for the ideal sheaf of the embedding. Increasing $t$ and solving the resulting linear systems finds such data. Clear a common denominator of the forms and let $W\ge1$ be the maximum sum of absolute coefficients of a form. At a rational point off the zeros of $s$, evaluation on primitive integral coordinates gives
$$
  t h_N=h([s n_j^t]_j)\le t h_P+\log W.
$$
Hence $B_0=W$ suffices, and the zero divisor of $s$ gives the finite exceptional set. $\square$

**Proof of Theorem 2.** Only the curves of Lemma 4 remain. Put $L_f=f^*\mathcal O(1)$ and $L_g=g^*\mathcal O(1)$. Choose a small positive rational $\eta$ such that
$$
 F=\alpha L_f+\beta L_g+\gamma(K_C+\Sigma)-T
      -\gamma\eta(L_f+L_g)
$$
has positive degree; (4) gives a strict margin. Use the coordinate heights for $L_f,L_g$, their product list for $L_f+L_g$, and the pullback of (3) for $T$. Present $K_C+\Sigma$ by a difference of generating lists, for instance by twisting by a sufficiently high hyperplane power and subtracting the twist. Lemma 5 yields
$$
  G\le h_T\le\alpha\log x+\beta\log y+
      \gamma h_{K_C+\Sigma}-\gamma\eta H+B_0
$$
outside a computable finite set.

Apply (2) on $C$ with boundary $\Sigma$, big bundle $L_f+L_g$, the same heights and $\eta$, and an integer $c\le-B_0/\gamma$. Here $N_S^{(1)}(\Sigma,P)\le U$: outside finitely many primes, reduction commutes with $(f,g)$ and sends $\Sigma$ into the coordinate boundary. To find such primes, spread the projective curve, the morphism and the finite boundary over a localization of $\mathbb Z$. The identities for the morphism on affine charts, the absence of base points and the inclusion of $\Sigma$ in the inverse image of the boundary are certified by polynomial identities over $\mathbb Q$ (for support inclusions, use the Nullstellensatz). Inverting their denominators suffices. At every remaining prime not dividing $xy$ both coordinates reduce to finite nonzero values.

The exceptional set in (2) is now zero-dimensional. Substitution gives $G\le\alpha\log x+\beta\log y+\gamma U$, as claimed. All point lists come from finite algebraic computations, explicit bounded searches, or the computable closed sets in (2). Factoring integers and clearing rational exponents tests the remaining pairs exactly. $\square$

## 4. Varying bases and a limitation

**Corollary 6.** For rational $\varepsilon>0$ one can compute $M$ such that for every pair of multiplicatively independent integers $a,b\ge2$ and every $m,n\ge M$,
$$
 \log\gcd(a^m-1,b^n-1)
    \le\varepsilon\max\{m\log a,n\log b\}.
$$

**Proof.** In (1) take $\alpha=\beta=\varepsilon/4$ and $\gamma=33/\varepsilon^2$. Choose $M\ge4\gamma/\varepsilon$ with $2^M$ larger than every coordinate on the exceptional list. At $x=a^m,y=b^n$ one has $U\le\log a+\log b\le H/M$. Thus $G\le(\varepsilon/4+\gamma/M)H\le\varepsilon H/2$, which suffices. $\square$

One cannot simply keep the coefficient of $U$ from the surface estimate on every exceptional curve. Take $t=2^k$, $x=t^6$ and $y=(t+1)^6$. The two integers are coprime and hence independent. Modulo $t^2+t+1$ we have $t^3\equiv1$ and $t+1\equiv-t^2$, so
$$
 \gcd(x-1,y-1)\ge t^2+t+1,
 \qquad \operatorname{rad}(xy)\le2(t+1).
$$
Consequently (1) fails infinitely often if $6(\alpha+\beta)+\gamma<2$. In particular $\gamma=1$ does not work for arbitrarily small $\alpha,\beta$.

## AI Usage

OpenAI Dot developed and checked the argument and drafted the note for OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. W. Feit and J. G. Thompson. [A solvability criterion for finite groups and some consequences](https://doi.org/10.1073/pnas.48.6.968). Proc. Natl. Acad. Sci. USA 48 (1962), 968–970, esp. p. 970.

2. N. M. Stephens. [On the Feit–Thompson conjecture](https://doi.org/10.1090/S0025-5718-1971-0297686-1). Math. Comp. 25 (1971), 625.

3. C. Hannusch. [The Feit–Thompson conjecture: an example for mathematical research based on contradictory sources](https://doi.org/10.20944/preprints202403.1214.v1). preprint (2024).

4. Y. Hirakawa, T. Kashio, R. Sekigawa, N. Takada and S. Yamamoto. [A note on the second supplementary law of rational power residue symbols](https://arxiv.org/abs/2504.11666v2). arXiv:2504.11666v2 (2025), Remark 1.7(2).

5. Y. Bugeaud, P. Corvaja and U. Zannier. [An upper bound for the G.C.D. of $a^n-1$ and $b^n-1$](https://doi.org/10.1007/s00209-002-0449-z). Math. Z. 243 (2003), 79–84.

6. J. H. Silverman. [Generalized greatest common divisors, divisibility sequences, and Vojta's conjecture for blowups](https://arxiv.org/abs/math/0407415). Monatsh. Math. 145 (2005), 333–350, Theorem 2 and Example 1.

7. A. Noubissie. [On quantitative aspects of ideal membership certificate and GCD inequality for polynomials evaluated at almost units](https://arxiv.org/abs/2611.11341). arXiv:2611.11341 (2026).

8. OpenAI. [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L253-L285). preprint (11 December 2026), Theorem A, revision 0a7d702.

9. P. Corvaja and U. Zannier. [Greatest common divisors of $u-1,v-1$ in positive characteristic and rational points on curves over finite fields](https://doi.org/10.4171/JEMS/409). J. Eur. Math. Soc. 15 (2013), 1927–1942, Theorem 1 (characteristic zero), restating their Corollary 2.3 in J. Algebraic Geom. 17 (2008), 295–333.

