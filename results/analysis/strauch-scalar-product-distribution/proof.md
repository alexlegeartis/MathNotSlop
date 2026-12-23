# Original question

Let $U_i,V_i$ be independent uniform variables on $[0,1]$, and let $$g_s(x)=\Pr\left(\sum_{i=1}^s U_iV_i<x\right).$$ Strauch (Strauch 2003, Remark 1, p. 471) asks for $g_s(x)$ on $[1,s]$, where the small-$x$ formula no longer covers the whole support. The same problem is reposed in (Strauch 2013, sec. 1.24). This is the scalar-product distribution, not the separate determinant or mixed-product question. A uniformly distributed sequence of pairs of vectors has this limiting distribution by the usual equidistribution theorem, since the level boundary has Lebesgue measure zero. Each product has density $f(z)=-\log z$ on $(0,1)$, so the convolution representation is classical. The purpose is to evaluate it in finite standard iterated integrals, or by an explicit convergent spline series, rather than leave an $s$-fold integration.

# Finite hyperlogarithmic formula

Define $H_0(x)=1_{\{x>0\}}$. Recursively put $H_s=0$ outside $(0,s)$ and, for $0<x<s$, set $$H_s(x)=s\int_x^s\frac{H_{s-1}(t)-H_{s-1}(t-1)}t\,dt .$$ Then the full answer on $0\le x\le s$ is $$\label{eq:ans}
 g_s(x)=\frac1{(s-1)!}\int_0^x (x-t)^{s-1}H_s(t)\,dt.$$ For $x\le0$ use zero; for $x\ge s$ use one.

To prove the identity, write $\widehat f(p)=\int_0^1e^{-pz}(-\log z)\,dz$ and $L(p)=p\widehat f(p)$. Integration or Fubini yields $$L(p)=\int_0^p\frac{1-e^{-u}}u\,du.$$ The recurrence gives $H_s(x)=O(1+|\log x|^s)$ near zero by induction, and integrability and continuity away from zero for $s\ge1$ (with the appropriate one-sided limits at the boundary). Multiplying its derivative by $x$ and taking Laplace transforms gives $$(p\widehat H_s(p))'=s(1-e^{-p})\widehat H_{s-1}(p).$$ These integrations by parts are justified by the logarithmic bound at zero and the zero endpoint at $s$; $xH_s(x)\to0$ as $x\downarrow0$. Starting from $\widehat H_0(p)=1/p$, and using $p\widehat H_s(p)\to0$ as $p\downarrow0$ for $s\ge1$, induction gives $p\widehat H_s(p)=L(p)^s$. The transform of the right-hand side of <a href="#eq:ans" data-reference-type="eqref" data-reference="eq:ans">[eq:ans]</a>, extended to $x>0$ by the same integral, is $\widehat H_s(p)/p^s=\widehat f(p)^s/p$, the transform of the distribution function of the sum. Laplace uniqueness proves the identity.

More explicitly, on each interval $(j,j+1)$, $0\le j<s$, $H_s$ is a finite linear combination of standard iterated integrals with alphabet $\{0,1,\ldots,s-1\}$ and length at most $s$. Define $$I_{a,w}(x;b)=\int_b^x \frac{I_w(t;b)}{t-a}\,dt,
 \qquad I_{\varnothing}(x;b)=1,$$ using the midpoint $b=j+1/2$ of the interval. This assertion follows by induction: the shifted term $H_{s-1}(x-1)$ shifts every letter of its word by one and uses the corresponding shifted base point; differentiation of $H_s$ multiplies the resulting combination by $1/x$, and taking the primitive prefixes letter zero. Fix the constants right-to-left by $H_s(s)=0$ and the finite matching values at internal knots. These constants are evaluations or limits of the standard iterated integrals, not unknown parameters. Formula <a href="#eq:ans" data-reference-type="eqref" data-reference="eq:ans">[eq:ans]</a> multiplies these by a polynomial; integration by parts and polynomial division by $t-a$ reduce the antiderivative to polynomials times the same iterated integrals, terminating by length. Thus this is a finite symbolic formula in standard hyperlogarithms on every interval.

# An elementary nonrecursive series

There is also a uniformly convergent formula requiring no special-function notation. For each positive integer vector $k=(k_1,\ldots,k_s)$ define the finite spline $$\begin{split}
 I_k(x)={}&\sum_{J\subseteq[s]}\ \,\sum_{d}
 (-1)^{|J|+|d|}\prod_{i\notin J}\binom{k_i}{d_i}
 \frac{\prod_i d_i!}{(s+|d|)!}(x-|J|)_+^{s+|d|},\\
 & d_i=k_i\ (i\in J),\qquad 0\le d_i\le k_i\ (i\notin J).
 \end{split}$$ Then $$g_s(x)=\sum_{k_1,\ldots,k_s\ge1}\frac{I_k(x)}{\prod_i k_i}.$$ If only $1\le k_i\le K$ are retained in every coordinate, the error is nonnegative and at most $1-(K/(K+1))^s\le s/(K+1)$, uniformly in $x$. Indeed $-\log z=\sum_{k\ge1}(1-z)^k/k$ on $(0,1)$, with nonnegative terms. Integrating each product term over the cube cut by $\sum z_i<x$, inclusion–exclusion on the conditions $z_i\le1$ and shifting $z_i$ by one in every violated coordinate give exactly the displayed finite polynomial sum by the monomial simplex integral. Thus $I_k(x)\ge0$ despite the signed formula. Each product term has full mass $\prod_i 1/[k_i(k_i+1)]$, proving the uniform truncation bound by the telescoping series. This is an explicit elementary nonrecursive series in all dimensions.

# The two-dimensional interval

For $1\le x\le2$ let $y=x-1$. Directly from the recurrence, $$H_2(x)=-\frac{\pi^2}{6}-2\log(x-1)\log x-2\operatorname{Li}_2(1-x).$$ Using $g_2(2)=1$ and $g_2'(2)=0$, integration by parts in $g_2(x)=1+\int_x^2(t-x)H_2(t)\,dt$ gives $$g_2(x)=1+\int_y^1\frac{(z-y)^2\log z}{1+z}\,dz .$$ Polynomial division and the elementary dilogarithm primitive yield $$\begin{split}
 g_2(1+y)={}&\frac74+y-\frac74y^2+
       (\tfrac32y^2+y)\log y\\
 &-(1+y)^2\left[\frac{\pi^2}{12}+\log y\log(1+y)
                       +\operatorname{Li}_2(-y)\right].
 \end{split}$$ The endpoint values are defined by limits; in particular $g_2(1)=7/4-\pi^2/12$ and $g_2(2)=1$. This explicitly includes the formerly requested interval. The higher-dimensional finite hyperlogarithmic formula does not assert reduction to elementary functions.

# AI Usage

An OpenAI Dot research agent derived the Laplace recurrence, finite hyperlogarithmic reduction and explicit spline formula; OpenAI Dot prepared the manuscript.

# AI Reviewers

A separate OpenAI Dot mathematical review checked the source question, transform recurrence, interval constants, inclusion–exclusion and truncation bound. No human peer review or formal verification is claimed.





Strauch, Oto. 2003. “On Distribution Functions of Sequences Generated by Scalar and Mixed Product.” *Mathematica Slovaca* 53 (5): 467–78. <https://dml.cz/bitstream/handle/10338.dmlcz/136893/MathSlov_53-2003-5_3.pdf>.





———. 2013. “Unsolved Problems.” *Tatra Mountains Mathematical Publications* 56: 109–229. <https://doi.org/10.2478/tmmp-2013-0029>.




