# Explicit scalar-product distribution functions in Strauch’s problem (2003)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 23 December 2026; revised 1 January 2027.

## Abstract

We give explicit formulas for the scalar-product distribution in Oto Strauch's 2003 question in every positive dimension. A one-dimensional recurrence yields finite iterated logarithmic integrals on each unit interval. An elementary spline series with rational coefficients converges uniformly, with an explicit truncation bound. In dimension two the formula on the previously requested interval involves logarithms and the dilogarithm.

Let $s$ be a positive integer, and let $U_i,V_i$, $1\leq i\leq s$, be mutually independent random variables uniform on $[0,1]$. Write 

$$
g_s(x)=\Pr\!\left(\sum_{i=1}^s U_iV_i<x\right).
$$

 Strauch [4, §2, pp. 468--469, Remark 1, p. 471] studies this distribution and poses its explicit evaluation; he repeats the question in [5, §1.24, p. 161].

> Give an explicit formula for $g_s(x)$ on $[1,s]$, including the cases $s=2,3$.
>
> — [Strauch, Remark 1, p. 471 (2003), paraphrased](https://dml.cz/bitstream/handle/10338.dmlcz/136893/MathSlov_53-2003-5_3.pdf#page=6)

For a jointly uniformly distributed sequence of pairs of vectors in $[0,1]^{2s}$, Strauch identifies the limiting distribution with this cube volume. The level set of the scalar product has volume zero: after all coordinates except $V_1$ are fixed with $U_1>0$, it contains at most one value of $V_1$; the exceptional set $U_1=0$ is null. By equidistribution the cube-volume limit therefore holds. Each product has density $f(z)=-\log z$ on $(0,1)$, zero elsewhere, and the source already gives the resulting integral of the product density.

Strauch obtains small-argument formulas, crediting L. Habsieger's general formula for $0<x<1$ in [4, p. 470] and [5, §1.24]. In particular the value $g_2(1)=7/4-\pi^2/12$ is contained in the 2003 formula. We evaluate the full distribution, including the interval beyond 1, by finite standard iterated integrals and a separate elementary series with explicit uniform truncation error.

## A one-variable recurrence

**Theorem 1.** Set $H_0(x)=1_{\{x>0\}}$, and recursively define $H_s(x)=0$ outside $(0,s)$, with 

$$
H_s(x)=s\int_x^s\frac{H_{s-1}(t)-H_{s-1}(t-1)}{t}\,dt
\quad (0<x<s).
$$

 Then the full distribution is 

$$
g_s(x)=\frac{1}{(s-1)!}\int_0^x(x-t)^{s-1}H_s(t)\,dt,\quad x\geq0.
$$

 It equals zero for $x\leq0$ and one for $x\geq s$. Here and below a function's value at a single endpoint in an integral is immaterial.

*Proof.* The factor $1/t$ in the recurrence suggests multiplying a Laplace transform by its parameter: doing so removes an inner exponential integral. For an integrable function $h$ supported on the positive half-line, put 

$$
(Rh)(x)=\int_{\mathbb R}1_{\{0<x<t\}}\frac{h(t)}{t}\,dt .
$$

 The integral of the absolute kernel over $x$ is $|h(t)|$ if $t>0$ and zero otherwise. Consequently the kernel is absolutely integrable on the plane, $Rh$ is integrable, and its support is bounded above whenever that of $h$ is. The difference $H_0(t)-H_0(t-1)=1_{(0,1]}(t)$ is integrable even though $H_0$ is not. Induction now shows that $H_s=sR[H_{s-1}-H_{s-1}(\,\cdot-1)]$ is integrable and zero outside $(0,s)$ for $s\geq1$. In particular $H_1=f$.

Write $\widehat h(p)=\int_0^\infty e^{-px}h(x)\,dx$. By Fubini, for $p>0$, 

$$
p\widehat {Rh}(p)=\int_0^\infty\frac{1-e^{-pt}}t h(t)\,dt .
$$

 The absolute integrand is at most $p|h(t)|$, so the expression tends to zero at $p=0$. Its derivative at $p>0$ is $\widehat h(p)$: on any positive parameter interval the differentiated kernel is $e^{-pt}h(t)$, bounded by $|h(t)|$. Thus, with $P_s(p)=p\widehat H_s(p)$ and $P_s(0)=0$, 

$$
P_1'(p)=\frac{1-e^{-p}}p,\qquad
P_s'(p)=s(1-e^{-p})\widehat H_{s-1}(p)
       =sP_1'(p)P_{s-1}(p)\quad(s\geq2).
$$

 The shift in the second identity uses that $H_{s-1}$ is zero for nonpositive arguments. Put $L(p)=P_1(p)=\int_0^p(1-e^{-u})\,du/u$; the integrand has continuous value 1 at zero. Induction using the derivatives and the values at zero gives $P_s=L^s$.

The Laplace transform of the proposed right side is $\widehat H_s(p)/p^s$. Indeed, extend it by zero to the negative axis and use the convolution with $1_{\{x>0\}}x^{s-1}/(s-1)!$; the latter has transform $1/p^s$. The weighted convolution is absolutely integrable, as the product of the two absolute weighted integrals is finite. Integrating the CDF of the sum first in $x$ gives $\widehat f(p)^s/p$, by Fubini and the independence of the products. The transform identity just proved shows that these two transforms agree.

Both functions are continuous: the CDF is atomless, since one product has a density and is independent of the others; the proposed right side is continuous by dominated convergence on bounded $x$-intervals, using the integrable $H_s$ and the polynomial weight, ignoring $t=x$ in the case $s=1$. Both are absolutely integrable against $e^{-px}$ for each $p>0$; the CDF is bounded by one and the other function has polynomial growth. The continuous version of Lerch's Laplace uniqueness theorem [1, §II, pp. 345--347] therefore gives the stated pointwise equality. ◻

## Finite standard iterated integrals

The recurrence is a finite symbolic formula on each open unit interval, not merely a reduction to iterated numerical convolution. For a cell $(j,j+1)$, choose its midpoint $b=j+\tfrac12$ and define 

$$
I_\varnothing(x;b)=1,\qquad
I_{a,w}(x;b)=\int_b^x\frac{I_w(t;b)}{t-a}\,dt.
$$

 We use words of integer letters; no denominator has a zero in an open cell.

**Theorem 2.** On every cell $(j,j+1)$, $0\leq j<s$, the function $H_s$ is a finite real linear combination of words of length at most $s$ with all letters in $\{0,\ldots,s-1\}$. The function $g_s$ on the same cell is a finite linear combination of polynomials times such words. Endpoint values of the distribution follow by continuity, and the constants in these combinations can be evaluated from the adjacent cells.

*Proof.* At the initial step $H_0=1$ on every nonnegative cell. For positive indices, any cell outside the support has the zero combination. Given the claim for $s-1$, the term $H_{s-1}(x-1)$ on $j\geq1$ shifts every letter of its representing words by one; its base point shifts from $b-1$ to $b$. On the cell $j=0$ the shifted function is zero. The actual recurrence gives, for positive $b,x$, 

$$
H_s(x)=H_s(b)-s\int_b^x
  \frac{H_{s-1}(t)-H_{s-1}(t-1)}{t}\,dt .
$$

 The integrand is precisely the difference of the two finite combinations divided by $t$, and its integral prefixes letter zero. This yields the alphabet and length bound. To fix the constants without unknown parameters, start at $H_s(s)=0$ and proceed right-to-left. Each $H_s$ is continuous at each positive point: in the tail formula near $x_0>0$, the kernel is dominated by $2|H_{s-1}(t)-H_{s-1}(t-1)|/x_0$ and is pointwise continuous in $x$ except at $t=x_0$. This difference is integrable, including at the first step. Each local primitive therefore has a finite limiting value at its upper endpoint and at its lower endpoint if the latter is positive. Matching the values at these endpoints fixes the constants as evaluations or limits of the finite word combinations. At zero $H_s$ need not be continuous.

The remaining integration in the CDF formula also stays within finite polynomial-linear combinations of these words. For $w$ a word, $a$ an integer and $k\geq0$, integration by parts on the cell and polynomial division give 

$$
\frac{t^{k+1}}{t-a}=\sum_{i=0}^k a^{k-i}t^i+\frac{a^{k+1}}{t-a}.
$$

 Thus 

$$
\begin{aligned}
\int_b^x t^k I_{a,w}(t;b)\,dt
=\frac{1}{k+1}\bigg[&
\big(x^{k+1}-a^{k+1}\big)I_{a,w}(x;b)\\
&-\sum_{i=0}^k a^{k-i}\int_b^x t^i I_w(t;b)\,dt\bigg].
\end{aligned}
$$

 The lower boundary term vanishes by the definition of a nonempty word. The integrals remaining on the right involve strictly shorter words, and the empty word gives an elementary polynomial primitive. This proves termination. Expand $(x-t)^{s-1}$ in the CDF formula as a polynomial in $t$. Split the cumulative polynomial moments into their local cells; the integration constants are determined left-to-right starting with the value zero for $\int_0^0t^k H_s(t)\,dt$. All required endpoint values are finite limits of the local expressions, including at zero, because each weighted moment is integrable on bounded intervals. Consequently on every cell $g_s$ has an explicit finite polynomial-linear representation with the same alphabet and length bound. The values at integer knots follow by continuity. This does not claim elementary functions suffice in every dimension. ◻

## Elementary spline series

**Theorem 3.** For a positive integer vector $k=(k_1,\ldots,k_s)$, put $|d|=\sum_i d_i$ and 

$$
\begin{aligned}
I_k(x)={}&
\sum_{J\subseteq\{1,\ldots,s\}}\;
\sum_{\substack{d_i=k_i\;(i\in J)\\0\leq d_i\leq k_i\;(i\notin J)}}
(-1)^{|J|+|d|}\prod_{i\notin J}\binom{k_i}{d_i}\\
&\qquad\cdot\frac{\prod_i d_i!}{(s+|d|)!}(x-|J|)_+^{s+|d|}.
\end{aligned}
$$

 Then 

$$
g_s(x)=\sum_{k_1,\ldots,k_s\geq1}\frac{I_k(x)}{\prod_i k_i}.
$$

 The rectangular truncation $1\leq k_i\leq K$ has error between zero and $1-(K/(K+1))^s\leq s/(K+1)$, uniformly on the whole real axis.

*Proof.* For $0<z<1$ the series $-\log z=\sum_{k\geq1}(1-z)^k/k$ has nonnegative summands. Let 

$$
A_k(x)=\int_{\{0<z_i\leq1,\ \sum_i z_i<x\}}
                 \prod_i(1-z_i)^{k_i}\,dz.
$$

 In the positive simplex impose the upper bounds $z_i\leq1$ by inclusion--exclusion. In the summand whose violated coordinates are $J$, shift those coordinates by one. The new simplex has threshold $x-|J|$, the factors in the shifted coordinates are $(-z_i)^{k_i}$, and expansion of the unshifted factors gives the displayed signs and binomial coefficients. The monomial integral on the positive simplex of threshold $u>0$ is 

$$
\int_{\substack{z_i>0\\ \sum z_i<u}}\prod_i z_i^{d_i}\,dz
=\frac{\prod_i d_i!}{(s+|d|)!}\,u^{s+|d|}.
$$

 This follows from scaling by $u$ and the classical Dirichlet integral [3, Eq. 5.14.1], with parameters $d_i+1>0$. It equals zero when $u\leq0$. Hence $A_k=I_k$, proving in particular that each spline is nonnegative despite its signed formula.

For a single coordinate the full mass of the $k$-th density term is $1/[k(k+1)]$. The mass of its partial sum up to $K$ is $K/(K+1)$ by telescoping. The product of these partial densities is pointwise bounded by the full product density, and its mass is $(K/(K+1))^s$. Integrating the nonnegative difference on the cube cut gives the asserted uniform error bound; the last estimate follows from $1-(1-u)^s\leq su$ for $u=1/(K+1)$. Because the finite rectangles are cofinal among all finite collections of positive vectors, nonnegativity and the bound prove the full multiple sum. Each finite spline is continuous (the positive-part power has positive integer exponent), and the uniform limit is continuous as well. ◻

## Dimension two

**Theorem 4.** For $0<y\leq1$ the dimension-two distribution is 

$$
\begin{aligned}
g_2(1+y)={}&\tfrac74+y-\tfrac74y^2+
             (\tfrac32y^2+y)\log y\\
 &-(1+y)^2\big[\pi^2/12+\log y\log(1+y)+\operatorname{Li}_2(-y)\big].
\end{aligned}
$$

 Moreover $g_2(1)=7/4-\pi^2/12$ and $g_2(2)=1$.

*Proof.* The recurrence directly gives 

$$
H_2(1+y)=2\int_y^1\frac{\log z}{1+z}\,dz
=-\frac{\pi^2}{6}-2\log y\log(1+y)-2\operatorname{Li}_2(-y)
\quad(0<y\leq1).
$$

 Indeed $D(y)=\operatorname{Li}_2(-y)=-\int_0^y\log(1+z)\,dz/z$ for $y\geq0$ by [2, Eq. 25.12.2]. Its derivative for $y>0$ is $-\log(1+y)/y$, $D(0)=0$, and $D(1)=-\pi^2/12$ by [2, Eq. 25.12.4] at $-1$. The primitive $B(y)=\log y\log(1+y)+D(y)$ has derivative $\log y/(1+y)$, giving the identity. At $y=0$ the value is its finite matching limit $-\pi^2/6$.

For $x=1+y$, the CDF recurrence and $g_2(2)=g_2(3)=1$ imply $\int_0^2H_2(t)\,dt=0$ (subtract the two formulae, using $H_2=0$ above 2). Subtracting the left-hand integral from the formula at 2 then yields 

$$
g_2(x)=1+\int_x^2(t-x)H_2(t)\,dt
      =1+\int_y^1\frac{(z-y)^2\log z}{1+z}\,dz .
$$

 The second equality follows by integration by parts, using the derivative of $B$ and the vanishing boundary terms at $z=y,1$. A primitive of the final integrand for $z>0$ is 

$$
\begin{aligned}
&\Big(\tfrac12z^2-(1+2y)z\Big)\log z-\tfrac14z^2+(1+2y)z\\
&\qquad +(1+y)^2\big(\log z\log(1+z)+D(z)\big).\end{aligned}
$$

 Evaluating at 1 and $y$ gives the stated formula.

The endpoint $y=0$ is obtained by continuity, since $y\log y\to0$, $0\leq\log(1+y)\leq y$, and $D(y)\to0$. In particular $g_2(1)=7/4-\pi^2/12$ and $g_2(2)=1$. The value at 1 agrees with the small-argument formula of Strauch [4, Theorem 1, p. 470]. ◻

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c421cd4c2eef6892f1d1736b0816a3f968443856/results/analysis/strauch-scalar-product-distribution/lean) checks the recurrence, the finite polynomial--word representation, the spline formula and its uniform error, and the dimension-two evaluation for the actual density integrals and the original cube volume. Four established results are supplied as explicit proposition inputs: Strauch's cube-to-density reduction [4, pp. 468--469], the Dirichlet integral [3, Eq. 5.14.1], Laplace uniqueness [1, §II], and $\operatorname{Li}_2(-1)=-\pi^2/12$ [2, Eq. 25.12.4]. The elementary equidistribution-to-volume boundary argument above is given in prose, not formalized separately. The earlier [Cslib-frontier formalization of Laplace uniqueness](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Analysis/LaplaceTransform/Uniqueness.lean#L240) covers the generic continuous-function uniqueness statement; it is not imported or replayed here. The other steps are checked without additional assumptions. All twenty-nine modules were independently replayed and the twenty-eight reported axiom checks use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the proof, checked source formulations, and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and formal coverage, independently replaying the twenty-nine modules. This is not human peer review.

## Revision history

The revised note gives the matched formalized proof, makes the four prior inputs explicit, and clarifies the endpoint evaluations and earlier small-argument formulas. The mathematical conclusions are unchanged from the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/strauch-scalar-product-distribution/note.pdf).

## References

1. Matyáš Lerch, “Sur un point de la théorie des fonctions génératrices d’Abel,” *Acta Mathematica* 27 (1903), 339–351. [DOI](https://doi.org/10.1007/BF02421315), [primary](https://dml.cz/bitstream/handle/10338.dmlcz/501554/Lerch_01-0000-179_1.pdf).
2. NIST Digital Library of Mathematical Functions, [Chapter 25: Zeta and Related Functions](https://dlmf.nist.gov/25.12).
3. NIST Digital Library of Mathematical Functions, [Chapter 5: Gamma Function](https://dlmf.nist.gov/5.14.E1).
4. Oto Strauch, “On distribution functions of sequences generated by scalar and mixed product,” *Mathematica Slovaca* 53(5) (2003), 467–478. [Primary](https://dml.cz/bitstream/handle/10338.dmlcz/136893/MathSlov_53-2003-5_3.pdf).
5. Oto Strauch, “Unsolved Problems,” *Tatra Mountains Mathematical Publications* 56 (2013), 109–229. [DOI](https://doi.org/10.2478/tmmp-2013-0029), [primary](https://www.sav.sk/journals/uploads/0123133210Strauc.pdf).
