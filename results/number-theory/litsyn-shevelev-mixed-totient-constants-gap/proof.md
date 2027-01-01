# A gap in mixed totient constants (2007)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 27 December 2026; revised 1 January 2027

## Abstract
We prove that the mixed totient constants of Litsyn and Shevelev (2007) are not dense between their extremal values. Elementary bounds on each local factor show that the all-infinite and all-one choices are the two endpoints. The parameters at the four smallest primes separate the attainable constants into two bands, leaving an explicit open gap.

Litsyn and Shevelev [3, Theorem 14, p. 32, (103)] obtained an Euler product for the quadratic leading coefficient in the summatory function of their mixed totient functions. They allow one independent parameter at each prime, including the value $\infty$. The two constants at the uniform parameter choices are displayed in their Open Problem 9. Their all-one case was already known from work of Cohen and Hagis [1], as they indicate after Theorem 6 on p. 17; the numerical evaluation is credited to Finch on p. 18.

> Are the mixed totient constants dense in the interval between $3/\pi^2$ and the constant obtained by taking all prime parameters equal to one?
> [Litsyn and Shevelev, Section 12, Open Problem 9, p. 34 (2007)](https://math.colgate.edu/~integers/h33/h33.pdf#page=34) [3] (paraphrased).

We address the range of these constants, not the proof of the arithmetic asymptotic itself. In the notation of (103), the constants are
$$
 a_{\mathbf k}=\frac12\prod_p F_p(k_p),\qquad
 F_p(k)=\prod_{j\ge0}\left[1-
 \left(\frac{q_j^k-1}{q_j^{k+1}-1}\right)^2\right],
 \qquad q_j=p^{(k+1)^j},
$$
where $p$ runs over the primes, $k_p\in\{1,2,\ldots,\infty\}$ independently, and $F_p(\infty)=1-p^{-2}$. Let $B=\tfrac12\prod_p(1-p^{-2})$ and $A=\tfrac12\prod_p F_p(1)$. The upper endpoint can also be written as $\tfrac12\prod_{q\in Q^{(1)}}(1-(q+1)^{-2})$, where $Q^{(1)}=\{p^{2^j}:p\text{ prime},\ j\ge0\}$, by the distinctness of these prime powers.

**Theorem 1.** The minimum and maximum of $a_{\mathbf k}$ are respectively $B=3/\pi^2$ and $A$, attained by the all-infinite and all-one parameter choices. Every $a_{\mathbf k}$ satisfies one of the strict inequalities
$$
               a_{\mathbf k}<0.9963A
                  \qquad\text{or}\qquad
               a_{\mathbf k}>0.9966A.
$$
The interval $(0.9963A,0.9966A)$ lies strictly inside $(B,A)$.

**Proof.** We first compare the local factors by an algebraic estimate. Put
$$
         r(q,k)=\frac{q^k-1}{q^{k+1}-1},
         \qquad z=p^{k+1}
$$
for each finite $k\ge1$. Then $0<r(q,k)<q^{-1}$ for $q>1$. Also $q_j=z^{(k+1)^{j-1}}\ge z^j$ for $j\ge1$, since $2^{j-1}\ge j$ for these $j$. Consequently,
$$
           \sum_{j\ge1} r(q_j,k)^2
                  \le \sum_{j\ge1} z^{-2j}
                  =\frac{1}{z^2-1}.
$$
The first term has a useful margin:
$$
\begin{aligned}
 \frac1p-r(p,k)&=\frac{p-1}{p(z-1)},\\
 \frac1{p^2}-r(p,k)^2
   &\ge\frac{p-1}{p^2(z-1)}
    \ge\frac{1}{z^2-1}.
\end{aligned}
$$
The last inequality follows from $(p-1)(z+1)\ge p^2$ for $p\ge2$ and $z\ge p^2$. Therefore the sum of all the squared terms in the local product is at most $1/p^2$. For any finite family of numbers $0\le x_j\le1$, induction gives $\prod_j(1-x_j)\ge1-\sum_j x_j$. Passing to the decreasing limit of the finite products gives
$$
                            F_p(k)\ge1-p^{-2}.
$$
This includes infinity by definition.

For finite $k\ge2$, the first factor bounds the product by
$$
       U_p=1-\left(\frac{p+1}{p^2+p+1}\right)^2,
$$
since $r(p,k)=p^{-1}-(p-1)/(p(p^{k+1}-1))$ increases with $k$; infinity also obeys this bound. For $k=1$ the first term is $1-(p+1)^{-2}$, and the geometric estimate for the later terms just established gives
$$
       F_p(1)\ge L_p=\left(1-\frac1{(p+1)^2}\right)
                         \left(1-\frac1{p^4-1}\right).
$$
After multiplying by the positive denominator $(p+1)^2(p^4-1)(p^2+p+1)^2$, the difference $L_p-U_p$ is the polynomial, with $t=p-2\ge0$,
$$
        p(44+348t+540t^2+377t^3+138t^4+26t^5+2t^6)>0.
$$
It follows that
$$
             1-p^{-2}\le F_p(k)\le F_p(1),
$$
with strict upper inequality for every $k\ne1$. All prime products converge: their factors are at most one, and their finite products are bounded below by the corresponding products of $1-p^{-2}$. For any finite set of primes up to $M$, this latter product is at least
$$
                \prod_{n=2}^M(1-n^{-2})=\frac{M+1}{2M}>\frac12 .
$$
Thus $A,B$ and all $a_{\mathbf k}$ are positive, and termwise comparison gives $B\le a_{\mathbf k}\le A$. Both endpoints are attained. The Euler product and Euler's classical series evaluation [2, Section 11] give
$$
              B=\frac12\left(\sum_{n\ge1}n^{-2}\right)^{-1}
                =\frac3{\pi^2}.
$$
Here the finite inverse products expand as the convergent sum of $n^{-2}$ over integers having prime factors in the chosen finite set; as the set increases all positive integers are included.

We next divide by the positive constant $A$. The ratio of the two infinite products equals the product of their local ratios, since the finite denominator products tend to $2A>0$. If any of $p=2,3,5,7$ has $k_p\ne1$, all other local ratios are at most one, and the exceptional ratio is at most $U_p/L_p$. In prime order the four bounds are
$$
       \frac{675}{686},\qquad \frac{13056}{13351},\qquad
       \frac{4155840}{4190921},\qquad \frac{23296000}{23383053}.
$$
Each is strictly less than $9963/10000$ by cross multiplication. This proves the first band.

If all four parameters equal one, use the lower bound for $F_p(k_p)$ and the first-factor upper bound for $F_p(1)$:
$$
\begin{aligned}
  \frac{a_{\mathbf k}}{A}
     &\ge \prod_{p>7}\frac{1-p^{-2}}{1-(p+1)^{-2}}
       =\prod_{p>7}(1-\ell_p),\\
  \ell_p&=\frac{2p+1}{p^3(p+2)}<\frac2{p^3}.
\end{aligned}
$$
The small primes and integer ceilings $c_p=\lceil10^6\ell_p\rceil$ are listed below. The entries follow directly by dividing $10^6(2p+1)$ by $p^3(p+2)$ and rounding up; trial division by $2,3,5,7$ suffices to check this list of primes below $101$.
$$
\begin{array}{c|rrrrrrr}
 p&11&13&17&19&23&29&31\\
 c_p&1330&820&375&271&155&79&65\\ \hline
 p&37&41&43&47&53&59&61\\
 c_p&38&29&25&19&14&10&9\\ \hline
 p&67&71&73&79&83&89&97\\
 c_p&7&6&6&4&4&3&3
\end{array}
$$
The sum of the $21$ ceilings is $3272$. For the remaining primes we use the elementary telescoping estimate (valid for every integer $n\ge2$),
$$
             \frac2{n^3}\le\frac1{(n-1)^2}-\frac1{n^2}.
$$
Consequently the sum of the remaining deficits is at most
$$
             \sum_{n=101}^\infty
                \left(\frac1{(n-1)^2}-\frac1{n^2}\right)
             =\frac1{100^2}.
$$
Using the product deficit inequality again gives
$$
            \frac{a_{\mathbf k}}A
            \ge1-\frac{3272+100}{10^6}
            >\frac{9966}{10000}.
$$
This proves the second band, with no numerical approximation of the endpoints.

Finally all local factors of $A$ dominate those of $B$. The single prime $2$ gives $A/B\ge L_2/(1-2^{-2})=448/405>11/10$. Hence $0.9963A>B$, while $0.9963A<0.9966A<A$ by positivity. The open interval in the theorem is strictly internal and misses the entire set of constants, proving non-density.
∎

## Related work and scope
The two uniform-parameter constants are not new: Cohen and Hagis [1] studied the infinitary case (the all-one choice here), and Litsyn and Shevelev [3, Theorems 6 and 14] give the corresponding product formulas and the mixed product. The result here is the proof that these choices are extremal and that a strict interval inside them is omitted, which answers their Open Problem 9. We make no claim to a largest gap, nor to the other open problems in their paper.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0bbb5a45034aeeb49cb13e691315e5b38a4a15b8/results/number-theory/litsyn-shevelev-mixed-totient-constants-gap/lean) verifies the actual convergent products over the primes and the local factors, both attained product endpoints, the precise rational inequalities and the non-density conclusion. These parts are unconditional. To identify the lower product endpoint numerically as $3/\pi^2$, it uses the one explicitly typed established theorem $\sum_{n\ge1} n^{-2}=\pi^2/6$ of Euler [2], available also in Mathlib as [`hasSum_zeta_two`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452). This input was not imported into the checked dependency set; the Euler-product step itself is verified. Therefore the verification of the full numerical statement has this explicit classical input, not a new axiom. The seven modules were independently replayed using Lean 4.33.1 and Mathlib.

## AI Usage
OpenAI Dot developed the local factor comparisons and explicit rational gap. During formalization the probabilistic digit argument was replaced by the elementary margin estimate above, and the tail bound by a finite telescoping estimate.

## AI Reviewers
Separate AI review checked the source Euler product, all local and global inequalities, the classical series input and the seven-module Lean replay. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/number-theory/litsyn-shevelev-mixed-totient-constants-gap/note.pdf) used independent digits for the local lower bound and an integral tail estimate. These arguments have been replaced with algebraic and telescoping proofs matching the Lean version. The endpoint and gap conclusions are unchanged.

## References

[1] Graeme L. Cohen and Peter Hagis, Jr., [Arithmetic functions associated with the infinitary divisors of an integer](https://doi.org/10.1155/S0161171293000456), International Journal of Mathematics and Mathematical Sciences 16(2), 373–384 (1993).

[2] Leonhard Euler, [De summis serierum reciprocarum](https://scholarlycommons.pacific.edu/euler-works/41/), Commentarii Academiae Scientiarum Petropolitanae 7, 123–134 (1740).

[3] Simon Litsyn and Vladimir Shevelev, [On factorization of integers with restrictions on the exponents](https://math.colgate.edu/~integers/h33/h33.pdf), Integers 7, A33, 1–35 (2007).
