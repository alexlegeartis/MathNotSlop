# Perfect powers among crossed powers (Luca, 1997)

Alexey Kravatskiy  
Assisted by OpenAI Dot  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

## Abstract

Hotta's December 2026 preprint claims a classification of primitive hyperbolic Fermat–Catalan triples that implies Florian Luca's 1997 conjecture after checking the nonhyperbolic cases. We give a shorter alternative reduction using only Hotta's intermediate analytic square-versus-powers estimate, OpenAI's Beal theorem, and classical special cases. For coprime integers $x,y\ge2$ the only positive $n$th powers with $n\ge2$ are $3^2-2^3=1^n$. The reduction uses neither Hotta's full Fermat–Catalan classification nor his exhaustive search for the unrestricted square-versus-powers problem. The extra ingredients are a quadratic descent and a check of 383 small coprime pairs.

## 1. Original question and theorem

Crossed powers use each base as the exponent of the other. Luca separated the finiteness of weighted sums from the exact classification when the coefficients are $1$ and $\pm1$. In [Conjecture 2, p. 63](https://fs.unm.edu/SNBook8.pdf#page=64) of *Perfect Powers in Smarandache Type Expressions* (1997) he writes ([primary scan mirror](https://www.researchgate.net/profile/V-Seleacu-2/publication/348819514_PROCEEDINGS_OF_THE_FIRST_INTERNATIONAL_CONFERENCE_ON_SMARANDACHE_TYPE_NOTIONS_IN_NUMBER_THEORY_University_of_Craiova_Romania_21-22_August_1997/links/6011ff3545851517ef1e9a6d/PROCEEDINGS-OF-THE-FIRST-INTERNATIONAL-CONFERENCE-ON-SMARANDACHE-TYPE-NOTIONS-IN-NUMBER-THEORY-University-of-Craiova-Romania-21-22-August-1997.pdf#page=64)):

> The only solutions of the equation $x^y\pm y^x=z^n$ with $x,y,n\ge2$, $z>0$, $\gcd(x,y)=1$, are $(x,y,z,n)=(3,2,1,n)$.

In particular, the right side may be one. The claimed stronger classification in [Hotta, Theorem 1.4](https://hexagonmath.org/pdf/2612.02415v1#page=2) also implies this result, but the argument below uses only its preceding height estimate.

**Theorem 1.** For integers $x,y,n\ge2$, $z\ge1$, and $\sigma\in\{+1,-1\}$, if $\gcd(x,y)=1$ and $x^y+\sigma y^x=z^n$, then $(x,y,z,\sigma)=(3,2,1,-1)$. Conversely this tuple works for every integer $n\ge2$.

The numerical input for the last branch is cited as proved in Hotta's pinned preprint, not derived from an open conjecture or re-proved here. This is a proof via these specific reductions; this note itself has no Lean formalization.

## 2. The classical branches

If $z=1$ or $n$ is even, the right-hand side is a square. When $xy$ is even, [Luca–Mignotte, theorem, p. 651](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-30/issue-2/On-the-Equation-yxpm-xyz2/10.1216/rmjm/1022009287.pdf#page=1) gives exactly $3^2-2^3=1$. Its conclusion distinguishes the larger positive power from the smaller one, so in Luca's order $x=3,y=2,\sigma=-1$. When both $x,y$ are odd, either signed expression is even, so the unit cannot occur. [Le's theorem](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-37/issue-4/On-the-Diophantine-Equation-yx-xyz2/10.1216/rmjm/1187453105.pdf#page=1) excludes the difference from being a positive square in this odd case (with variables interchanged if needed). It remains to check the sum square for odd $x,y$, which we do in Sections 3 and 4.

Suppose now $z>1$ and $n\ge3$ is odd. If $x,y\ge3$, all three exponents are at least 3. For a difference move the subtracted positive term to the right and rewrite as a sum of two positive powers. [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L113-L118) then forces a common prime divisor of $x,y,z$, contrary to $\gcd(x,y)=1$.

The remaining odd-$n$ case has bases $2,t$ with $t\ge3$ odd. Then $z$ is odd. For the sum $t^2+2^t=z^n$, Luca's own [Theorem 4](https://fs.unm.edu/SNBook8.pdf#page=65) already rules out all $n>1$ for odd $t\ge3$. Its odd-$n$ argument is short. Put $b_0=2^{(t-1)/2}$. In the class-number-one ring $\mathbb Z[\sqrt{-2}]$, the conjugates $t\pm b_0\sqrt{-2}$ are coprime: any common prime would divide both $2t$ and $2b_0\sqrt{-2}$, hence would lie over 2, whereas the norm $z^n$ is odd. The units $\pm1$ are $n$th powers. Thus $t+b_0\sqrt{-2}=(a+b\sqrt{-2})^n$ with $a$ odd by the norm. The $\sqrt{-2}$-coefficient on the right is $b$ times an odd integer, since the first term is $na^{n-1}b$ and all remaining terms contain a factor 2 after dividing by $b$. Hence $|b|=b_0$ and $z=a^2+2b^2\ge2^t$. This contradicts $t^2+2^t<2^{3t}\le z^n$.

For a difference, rearrangement gives either $t^2+z^n=2^t$ or $t^2-z^n=2^t$. In [Bennett–Skinner, Theorem 8.4, p. 48](https://personal.math.ubc.ca/~bennett/BS.pdf#page=26), set $U=t$, $D=z>1$ odd, $m=n>2$ and $k=t>1$. The only respective quadruples $(|U|,m,k,D)$ are $(13,3,9,7)$ and $(71,3,7,17)$. Both violate $U=k$. Thus all odd exponents are accounted for.

## 3. The odd sum square with smaller base 3

**Lemma 2.** If $t\ge5$ is odd and $3\nmid t$, then $3^t+t^3$ is not a square.

**Proof.** Put $m=(t-1)/2$ and suppose $w^2-3(3^m)^2=t^3$. In the real quadratic field $K=\mathbb Q(\sqrt3)$, the ring of integers is $\mathbb Z[\sqrt3]$ and its class number is one: its discriminant is 12 and the real quadratic Minkowski bound is $\sqrt{12}/2<2$. The two principal ideals generated by $w\pm3^m\sqrt3$ are coprime. Indeed, any common prime divides their difference $2\cdot3^m\sqrt3$ and hence lies over 2 or 3; neither can divide their product $t^3$ because $\gcd(t,6)=1$. Factoring ideals thus gives
$
w+3^m\sqrt3=\eta(a+b\sqrt3)^3,\qquad a,b\in\mathbb Z,\quad \eta\in\mathbb Z[\sqrt3]^\times.
$
There is no norm-$-1$ unit, since $a^2-3b^2=-1$ is impossible modulo 3. The smallest unit greater than 1 in the distinguished real embedding is $2+\sqrt3$: any such unit has positive conjugate reciprocal, hence has positive integral coefficients $a,b$ and $b\ge1,a\ge2$. Reduction by powers of this least unit shows that all units are $\pm(2+\sqrt3)^j$. Absorbing $-1$ and cubes into the cubic factor, we may take $\eta=(2+\sqrt3)^s$, $s\in\{-1,0,1\}$. Norms then give $a^2-3b^2=t$, in particular $3\nmid a$.

The $\sqrt3$-coefficient of $(a+b\sqrt3)^3$ is $3b(a^2+b^2)$, and its rational coefficient is congruent to $a^3$ modulo 3. Since $(2+\sqrt3)^{\pm1}=2\pm\sqrt3$, if $s=\pm1$ then the $\sqrt3$-coefficient of the right-hand side is $\pm a^3\not\equiv0\pmod3$. This contradicts the coefficient $3^m$ on the left. Thus $s=0$ and $3b(a^2+b^2)=3^m$. The positive integer $a^2+b^2$ is prime to 3, because $3\nmid a$ and a square modulo 3 is 0 or 1. It follows that $a^2+b^2=1$. But $b\ne0$, which now forces $a=0$, a contradiction. $\square$

## 4. The odd sum square with both bases at least 5

Order the odd bases $5\le x<y$; equality is excluded by coprimality. Suppose $x^y+y^x=w^2$. If $y\ge11$, write
$
 A+w^2=C,\qquad A=-y^x,\quad C=x^y.
$
The absolute values of $A,C$ are powers of bases $y,x>1$, with respective exponents $x\ge5$ and $y\ge11$; also $\gcd(A,C)=1$ and $w>1$. The hypotheses of [Hotta, §12 (12.1), pp. 21–24](https://hexagonmath.org/pdf/2612.02415v1#page=21) allow signed $A,C$ and do not require prime exponents. Since $\log t/t$ is strictly decreasing for $t\ge3$, we have $C>|A|$. This places us in Hotta's $Z$ case.

The analytic estimate [Hotta, (12.5), p. 24](https://hexagonmath.org/pdf/2612.02415v1#page=24), preceding any search, bounds $H=\log\max\{|A|,|C|,w^2\}$. For the $Z$ case its numerator is at most
$
\log59 + 24(0.302317)+(20+1.381)\log 2+4\log3,
$
and its denominator is $3691/11000$. In particular $H<132\log2$. For an independent check of this last rounding, use $\log59<4.0776$, $0.6931<\log2<0.6932$ and $\log3<1.0987$; the rational upper bound for the displayed quotient is less than $132\cdot0.6931$. These elementary logarithmic bounds also follow by range reduction to $[1,2]$ and the identity $\log q=2\sum_{j\ge0}v^{2j+1}/(2j+1)$, $v=(q-1)/(q+1)$, with its geometric tail bound.

Consequently $4^y<x^y\le e^H<2^{132}$, so $y<66$. If $y<11$, it already lies in the same range. The full residual box is $5\le x<y\le65$ with both bases odd and coprime. The following complete certificate uses exact integer arithmetic:
    
    from math import gcd, isqrt
    tested = 0
    for x in range(5, 66, 2):
        for y in range(x + 2, 66, 2):
            if gcd(x, y) != 1:
                continue
            v = x**y + y**x
            if isqrt(v)**2 == v:
                raise RuntimeError((x, y, v))
            tested += 1
    print(tested)  # 383

The same finite box was replayed using independent BigInt binary integer roots; all 465 odd pairs were checked for coprimality, leaving 383 square tests and no hits. This completes the last branch and proves Theorem 1.

## Related Work

Luca's weighted equation with fixed coefficients is Conjecture 1 of the same paper, a separate problem. His Theorem 1 gives an $abc$-conditional finiteness result for that weighted equation and his Theorem 2 gives a computable bound when the prime support of one base is bounded. We address only his exact, unweighted Conjecture 2, and classify rather than just bound the solutions.

[Luca–Mignotte (2000)](https://doi.org/10.1216/rmjm/1022009287) solved the square case with $xy$ even. [Le (2007)](https://doi.org/10.1216/rmjm/1187453105) solved the remaining difference-square case. For the sum square with $xy$ odd, [Wang (2013)](https://doi.org/10.1007/s10998-013-5083-5) instead derived a necessary condition involving the fundamental Pell solution of one base. For one base equal to 2, Luca's own Theorem 4 handles the sum; [Cohn (1992, 2003)](https://doi.org/10.4064/cm98-2-1) also handles it inside a broader classification. The two difference forms with odd output exponent are covered by [Bennett–Skinner (2004)](https://doi.org/10.4153/CJM-2004-002-2). No novelty is claimed for those cases. [Luca–Mignotte–Roy (2000)](https://doi.org/10.1017/S0017089500030044) treated the same crossed expressions with a product of factorials on the right, a different target.

Among recent inputs, [OpenAI's December 14, 2026 edition](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf), Theorem 1.1, gives the all-exponents-at-least-three exclusion. [Hotta, December 15, 2026, Hexagon 2612.02415v1](https://hexagonmath.org/2612.02415v1), Theorem 1.4, claims the stronger classification of primitive hyperbolic Fermat–Catalan triples. Its table and the finite nonhyperbolic cases also imply Luca's unweighted classification. We avoid invoking that theorem, the field/class-group calculations in Hotta §§11, 13–15, and the broad finite search in §12.6; we use only the analytic inequality (12.5). [Goel, December 15, 2026, Hexagon 2612.02411v1](https://hexagonmath.org/2612.02411v1), Theorem 1.3, gives an independent effective test of the base-2 odd-output-exponent branch, but is not an input in the proof above. [Vaskouski–Babayeva (2026)](https://doi.org/10.1016/j.jnt.2026.05.007) solve Zhang–Yuan's different triangular-exponents equation $x^y+y^z=z^x$. None of these comparisons is a claim of priority.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the reduction, checked the cutoff and ran the independent exact finite replay.

## AI Reviewers

A separate OpenAI Dot review independently checked the original question and Lemma 2. Another OpenAI Dot review checked the scope and specialization of the primary Bennett–Skinner and Hotta inputs. This is not human peer review or a Lean formalization.
