# The unique negative inflection of the unnormalized bivariate power mean (2020)

Written by Alexey Kravatskiy. Research led by OpenAI Dot.

## Original question

Let
$$
 A_p(a,b)=\left(\frac{a^p+b^p}{2}\right)^{1/p},\qquad a,b>0,\quad p\ne0.
$$
Tian, Ha and Xing [Problem 5, p. 7298 (2020)](https://www.aimspress.com/aimspress-data/math/2020/6/PDF/math-05-06-466.pdf#page=14) ask to describe the convexity of $p\mapsto 2^{1/p}A_p(a,b)$ on the negative and positive half-lines. They recall Yang's earlier positive-parameter log-convexity result [Lemma 6, p. 724 (2013)](https://files.ele-math.com/articles/jmi-07-65.pdf#page=14). Here the new classification concerns the negative-parameter half-line, where ordinary curvature is not determined by the sign of the curvature of the logarithm.

## Theorem

For $a,b>0$, define $F(p)=(a^p+b^p)^{1/p}$, $p\ne0$.
If $a\ne b$, let $c=\log(\max(a,b)/\min(a,b))>0$. For $t>0$, put
$$
 u=\frac1{1+e^t},\qquad L=\log(1+e^{-t}),\qquad
 A=L+tu,\quad B=t^2u(1-u),\quad
 T(t)=\frac{t(2A+B)}{A^2}.
$$
The function $T$ is strictly increasing from $0$ to $+\infty$.
Let $t_c>0$ be the unique root of $T(t_c)=c$, and set $p_c=-t_c/c$.
Then
$$
 \begin{array}{c|ccc}
 p&(-\infty,p_c)&p_c&(p_c,0)\cup(0,\infty)\\ \hline
 F''(p)&<0&0&>0 .
 \end{array}
$$
As $c$ increases from $0$ to $+\infty$, $p_c$ increases strictly from
$-(\log2)/2$ to $0$.
If $a=b$, the same curvature classification holds with $p_c=-(\log2)/2$.
Consequently the largest common interval of concavity on the negative half-line for all positive argument pairs is $(-\infty,-(\log2)/2]$; there is no nonempty negative open interval on which all the functions are convex.

## Proof

### Scalar reduction.

Write $x=\max(a,b)$, $y=\min(a,b)$. Suppose first $c=\log(x/y)>0$.
With $f(t)=L(t)/t$, splitting off the larger summand for $p>0$ and the smaller summand for $p<0$ gives
$$
 F(p)=x\exp(cf(cp))\quad(p>0),\qquad
 F(p)=y\exp(-cf(-cp))\quad(p<0).
$$
Put $v=1-u$ and $C=tB(1-2u)$. We have
$$
 L'=-u,\quad u'=-uv,\quad
 A'=-B/t,\quad B'=2B/t-B(1-2u),\quad (2A+B)'=-B(1-2u).
$$
Direct differentiation yields
$$
 f'=-\frac A{t^2},\qquad f''=\frac{2A+B}{t^3},\qquad
 f'''=-\frac{6A+3B+C}{t^4}.
$$
In particular $f'<0$ and $f''>0$, so the formula for positive $p$ gives strict log-convexity, and hence strict convexity, there.

For $p<0$ use $t=-cp$. Two differentiations give
$$
 F''(p)=c^3 F(p)(f'(t))^2\bigl(c-T(t)\bigr),
 \qquad T(t)=\frac{f''(t)}{(f'(t))^2}.
$$
Thus we need the full range and strict monotonicity of $T$.

### Monotonicity and range.

Since
$$
 T'=\frac{f'f'''-2(f'')^2}{(f')^3}
$$
and $f'<0$, it suffices to show $2(f'')^2-f'f'''>0$.
The identities above give
$$\begin{aligned}
 t^6[2(f'')^2-f'f''']&=2(2A+B)^2-A(6A+3B+C)\\
 &=2A^2+5AB+2B^2-AC\\
 &=2A^2+AB\left(5-t(2v-1)+\frac{2B}{A}\right).
\end{aligned}$$
Here $u\in(0,1/2)$, $v\in(1/2,1)$, and
$$
 L=-\log(1-u)=\int_0^u\frac{ds}{1-s}\le2u.
$$
In particular $A\le(t+2)u$, so
$$
 \frac{2B}{A}\ge\frac{2t^2v}{t+2}
    =2tv-\frac{4tv}{t+2}>2tv-4.
$$
The bracket in the preceding expansion is therefore strictly greater than
$5-t(2v-1)+2tv-4=1+t$. Hence $T'>0$.

As $t\downarrow0$, $A\to\log2$, $B\to0$, and $T(t)\sim2t/\log2\to0$.
As $t\to\infty$, $u\sim L\sim e^{-t}$, $v\to1$, and therefore
$$
 A\sim(1+t)e^{-t},\quad B\sim t^2e^{-t},\quad
 T(t)\sim t e^t\frac{t^2+2t+2}{(1+t)^2}\sim t e^t\longrightarrow\infty.
$$
There is exactly one $t_c$ with $T(t_c)=c$.
The sign of $c-T(-cp)$ is negative for $p<-t_c/c$ and positive for
$-t_c/c<p<0$. This proves the claimed unique inflection.

### Dependence on the argument ratio.

Let $R(t)=A^2/(2A+B)$, so $p_c=-R(t_c)$. Another differentiation gives
$$
 R'(t)=\frac{A^2B}{t(2A+B)^2}
 \left(t(2v-1)-4-\frac{2B}{A}\right).
$$
The same bound $2B/A>2tv-4$ makes the bracket strictly smaller than $-t$.
Thus $R$ strictly decreases from $(\log2)/2$ to $0$, using the endpoint asymptotics above. Since $t_c=T^{-1}(c)$ increases strictly, $p_c$ increases strictly with exactly the asserted range.

For $a=b$, $F(p)=a\exp((\log2)/p)$ and
$$
 F''(p)=F(p)\frac{(\log2)(\log2+2p)}{p^4},
$$
giving the same classification at the limiting threshold.

The common negative concavity interval now follows from
$p_c\ge-(\log2)/2$. It cannot be enlarged, since $p_c$ approaches
$-(\log2)/2$ for distinct arguments whose ratio approaches $1$, so at every
fixed $p>-(\log2)/2$ with $p<0$ some pair has $F''(p)>0$.
Likewise, at every fixed $p<0$, a sufficiently large argument ratio gives
$p_c>p$, so $F''(p)<0$. This excludes a common negative open interval of convexity.

## Related Work

Yang [Lemma 6, p. 724 (2013)](https://files.ele-math.com/articles/jmi-07-65.pdf#page=14) proved strict log-convexity on the positive half-line, and hence strict convexity there. We included a short derivation for completeness. The reciprocal identity $F(-p)=ab/F(p)$ turns this log-convexity into negative-parameter log-concavity, but not into ordinary concavity: the second derivative of an exponential depends on both the first and second derivatives of its logarithm. The monotonicity of $T$ resolves this remaining sign question for the unnormalized expression in Problem 5. It does not concern the normalized power mean $A_p$, which is the main subject of [Tian–Ha–Xing (2020)](https://doi.org/10.3934/math.2020466), or the other problems posed there.

## AI Usage

OpenAI Dot developed the proof, checked the original formulation and investigated related literature.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the full mathematical proof, the exact primary formulation and a scoped priority search. No human review or formal verification is claimed.
