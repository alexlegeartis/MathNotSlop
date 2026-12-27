::: slopquestion
Can one give an elementary construction of infinitely many pairwise-coprime positive triples $a+b=c$ with $\operatorname{rad}(abc)<c/(\log c)^\lambda$ for some $\lambda>1$?
:::

::: theorem
**Theorem 1**. *For every $\lambda>0$ there is an elementary explicit family of coprime positive $a+b=c$ with $c\to\infty$ and $\operatorname{rad}(abc)<c/(\log c)^\lambda$ eventually.*
:::

# A one-line construction

For $t=2^h$, $h\ge2$, take $$a=(t-1)^{t-2},\qquad c=(t+1)^{t+2},\qquad b=c-a.$$ Since $t$ is even the two bases are coprime. Both exponents are even, and expansion through degree three gives $$b\equiv 2t^2+(4t-2)t^2+
\frac{t^3-3t^2+14t-12}{3}t^3
=\frac{t^4(t^2-3t+14)}{3}\pmod {t^4}.$$ The final expression is an integer multiple of $t^4$ since $t^2\equiv1\pmod3$. Thus $t^4\mid b$. Since $t$ is a power of two, $\operatorname{rad}(b)\le2b/t^4$ and $\operatorname{rad}(ac)\le(t-1)(t+1)<t^2$. Therefore $\operatorname{rad}(abc)<2c/t^2$, which is $O(c(\log\log c/\log c)^2)$ because $\log c\sim t\log t$. This alone answers the original question for any $1<\lambda<2$.

# Arbitrary powers

Fix integer $m\ge2$. Select nonzero integer vectors $(u_i,v_i)_{i=1}^m$ such that $$F(T)=\sum_{i=1}^m(u_iT+v_i)\log(1+iT)\in T^{2m}\mathbb Q[[T]].$$ This is a fixed homogeneous rational linear system of $2m-1$ equations in $2m$ unknowns: explicitly $\sum_i i v_i=0$ and $$r\sum_i i^{r-1}u_i=(r-1)\sum_i i^r v_i,\qquad 2\le r\le2m-1.$$ Choose a nonzero solution by row reduction and clear denominators. Some $u_i\ne0$, for otherwise the first $m$ moment constraints on $v_i$ give an invertible Vandermonde system. For $t=(m!)^h$ and sufficiently large $h$, the signs of $e_i(t)=u_it+v_i$ are fixed. Define $$A=\prod_{e_i(t)>0}(1+it)^{e_i(t)},\qquad
C=\prod_{e_i(t)<0}(1+it)^{-e_i(t)}.$$ These bases are pairwise coprime: a common prime divides $(i-j)t$ but not $t$, hence divides $i-j$, and therefore divides $m!$ and $t$, a contradiction. Empty products are one. Since some exponent is eventually nonzero, the coprime integers $A,C$ are distinct. Put $c=\max(A,C)$, $a=\min(A,C)$, $b=c-a$. Let $L=2m$ and $D=((L-1)!)^m$. For the two fixed-sign groups form truncated rational polynomials $P_A(T),P_C(T)$ as products of $$\sum_{j=0}^{L-1}\binom{E_i(T)}j(iT)^j,\qquad E_i(T)=\pm(u_iT+v_i)$$ with the signs chosen to agree with the corresponding nonnegative exponent at actual $t$. All coefficients have denominators dividing $D$. Over $\mathbb Q[[T]]$ the generalized binomial identity shows that the products agree modulo $T^L$ with their respective exponential-of-logarithm expressions. Indeed the coefficient of each power is a polynomial in the formal exponent, so substitution of $E_i(T)$ is valid. Since $F(T)=O(T^L)$, $D(P_A-P_C)\in T^L\mathbb Z[T]$. At actual integers $t$, the finite truncations differ from ordinary binomial powers by integer multiples of $t^L$. Thus $t^{2m}\mid D(A-C)$. The integer $H=t^{2m}/\gcd(t^{2m},D)$ divides $b$, is at least $t^{2m}/D$, and all its prime factors divide $m!$. Hence $$\operatorname{rad}(b)\le\operatorname{rad}(m!)D b/t^{2m},\qquad
\operatorname{rad}(AC)\le\prod_{i=1}^m(1+it)\le(m+1)^mt^m.$$ Consequently $\operatorname{rad}(abc)=O_m(c/t^m)$. As some $u_i\ne0$, $\log c\sim L_m t\log t$ for a positive constant $L_m=\max(\sum_{u_i>0}u_i,-\sum_{u_i<0}u_i)$. Thus $$\operatorname{rad}(abc)=O_m\left(c\left(\frac{\log\log c}{\log c}\right)^m\right).$$ Choose any integer $m>\max(1,\lambda)$ to obtain the desired inequality eventually. This is a fixed explicit family: the only linear system depends on $m$, not on $h$.

# Scope

The source already credits Stewart and Tijdeman with much stronger unstructured existence estimates, and Bright [@bright] improves that direction by geometry of numbers. The present contribution is an elementary explicit formula, not a stronger existential lower bound for the quality of abc triples.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the binomial telescoping family, formal-logarithm linear constraints and integer radical bound. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the primary constructive question, exact low-degree binomial sum, Vandermonde constraints, denominator clearing and logarithmic growth.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
