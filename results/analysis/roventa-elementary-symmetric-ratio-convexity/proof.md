# Convexity of elementary symmetric ratios with a linear factor (2012)

Alexey Kravatskiy

## The question

For $x\in(0,\infty)^n$ write
$$
\sigma_j(x)=\sum_{1\le i_1<\cdots<i_j\le n}x_{i_1}\cdots x_{i_j},
\qquad \sigma_0(x)=1.
$$
We use the convention $\sigma_j=0$ when $j$ exceeds the number of variables. Rovența ([2012, Proposition 2 and Remark 2, p. 7](https://web.archive.org/web/20230330061922id_/https://journalofinequalitiesandapplications.springeropen.com/counter/pdf/10.1186/1029-242X-2012-159.pdf#page=7)) establishes Schur-convexity of the functions
$$
F_{kl}(x)=\frac{\sigma_1(x)\sigma_l(x)}{\sigma_k(x)},
\qquad 1\le l\le k\le n,
$$
and asks whether they are convex in the ordinary sense. We give a complete classification.

**Theorem.** For integers $1\le l\le k\le n$, the function $F_{kl}$ is convex on $(0,\infty)^n$ if and only if $l=k$.

## Proof

If $l=k$, then $F_{kk}=\sigma_1$ is linear. This includes $n=1$. Suppose $l<k$, so $n\ge2$.

For $t>0$ and $y\in(0,\infty)^{n-1}$, the defining sum yields
$$
\sigma_j(t,y)=t\sigma_{j-1}(y)+\sigma_j(y).
$$
Consequently,
$$
\begin{aligned}
\lim_{t\to\infty}\frac{F_{kl}(t,y)}t
&=\lim_{t\to\infty}
\left(1+\frac{\sigma_1(y)}t\right)
\frac{\sigma_{l-1}(y)+t^{-1}\sigma_l(y)}
{\sigma_{k-1}(y)+t^{-1}\sigma_k(y)}\\
&=\frac{\sigma_{l-1}(y)}{\sigma_{k-1}(y)}.
\end{aligned}
$$
The denominator is positive since $k-1\le n-1$; for $l=1$, the numerator is $1$.

Let $\mathbf{1}=(1,\ldots,1)\in\mathbb R^{n-1}$ and define
$$
C=\frac{\binom{n-1}{l-1}}{\binom{n-1}{k-1}}>0.
$$
For each $c>0$ this gives
$$
\lim_{t\to\infty}\frac{F_{kl}(t,c\mathbf{1})}{t}
=Cc^{l-k}.
$$
Consider
$$
u_t=(t,3\mathbf1),\qquad v=(1,\mathbf1),\qquad
w_t=\frac{u_t+v}{2}=\left(\frac{t+1}{2},2\mathbf1\right).
$$
All three points lie in the positive orthant. The preceding limits and $(t+1)/(2t)\to1/2$ give
$$
\lim_{t\to\infty}\frac{F_{kl}(w_t)
-\tfrac12\bigl(F_{kl}(u_t)+F_{kl}(v)\bigr)}t
=\frac{C}{2}\bigl(2^{l-k}-3^{l-k}\bigr)>0.
$$
The last inequality follows from $l-k<0$. Thus for all sufficiently large $t$ the midpoint inequality for a convex function fails. This proves the theorem.

## Relation to earlier work

The linear factor $\sigma_1$ is essential. The quotient $\sigma_l/\sigma_k$ is convex on the positive orthant for $l<k$, as follows from the convexity results for ratios of hyperbolic polynomials in [Krylov (1995), Theorem 6.4 and Corollary 6.5, pp. 891–892](https://doi.org/10.1090/S0002-9947-1995-1284912-8); see also [Bauschke, Güler, Lewis and Sendov (2001), Corollaries 2.15 and 4.6](https://doi.org/10.4153/CJM-2001-020-6). In particular, the restriction of $F_{kl}$ to a fixed-sum hyperplane is convex because the extra factor is constant there. This is compatible with the Schur-convexity established in the original article and does not imply ordinary convexity on the full orthant. The earlier Schur-convexity work ([Rovența, 2010](https://doi.org/10.52846/ami.v37i1.299)) treats related symmetric functions.

Rovența's later book ([2015, Chapter 2, Section 2](https://www.editurauniversitaria.ro/storage/publications/rasfoire/hhySMYLel0awcfG25Ogo8fCi8.pdf)) contains a chapter on Schur-convexity. Its publicly available preview does not extend to that section; its full contents could not be checked. The result here concerns the exact functions in Proposition 2 of the 2012 paper, without any assertion about the wider composite families or applications to elliptic equations.

## AI Usage
The research and preparation of this note were led by OpenAI Dot.
## AI Reviewers
An independent OpenAI Dot agent checked the original question, the complete midpoint argument and the distinction from earlier results on symmetric ratios.
