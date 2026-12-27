> Paraphrased original question: For $f(x)=x^3-2x+2$ and $g(x)=x-f(x)/f'(x)$, let $M$ consist of real starting points whose Newton sequences converge. Determine the limit $\lim_{R\to\infty}\lambda(M\cap(-R,R))/(2R)$, if it exists. This is the exact question from Yevhen Azarov's signed Lviv Scottish Book entry, Volume 3, p. 174, August 7, 2025.

> Source: [original question](https://mathoverflow.net/questions/506432/measure-of-convergence-of-iterated-sequences).


::: theorem
**Theorem 1**. *The symmetric asymptotic density of $M$ does not exist.*

::: proof
*Proof.* Put $a=\sqrt{2/3}$. Both local extrema of $f$ have positive value, since $f(\pm a)=2\mp4a/3>0$. Thus $f$ has exactly one real root $r<-a$. For $x<r$, $f'(x)>0$ and $f''(x)<0$. Concavity gives $$0=f(r)\le f(x)+f'(x)(r-x).$$ Consequently $x<g(x)\le r$. Iteration is monotone and bounded above by $r$; unless it reaches $r$ earlier, continuity and the fixed-point equation imply convergence to $r$. In particular $(-\infty,r]\subset M$.

The two poles of $g$ are excluded, as are points whose orbit reaches a pole. The domain of all iterates is a countable intersection of open domains of finite iterates. On this Borel set convergence is characterized by the Cauchy criterion, so $M$ is Borel. The excluded set is countable because each finite iterate is a nonconstant rational map.

The map has the explicit expression $$g(x)=\frac{2x^3-2}{3x^2-2},\qquad
g'(x)=\frac{6x f(x)}{(3x^2-2)^2}.$$ It is strictly increasing on $(a,\infty)$, tends to $-\infty$ at $a^+$, and tends to $+\infty$ at infinity. Its restriction to this interval is therefore a smooth bijection onto $\mathbb R$. Let $h:\mathbb R\to(a,\infty)$ be its inverse and put $\rho=3/2$. For $x>a$ we have $g(x)<x$, hence $h(x)>x$. It follows that $h^k(y)\to+\infty$ for each real $y$: after one step the iterates increase, and a finite limit would give a fixed point above $a$.

Polynomial division and differentiation at positive infinity give $$g(x)=\tfrac23 x+O(x^{-1}),\qquad
g'(x)=\tfrac23+O(x^{-2}).$$ Inverting these estimates gives $$h(y)=\rho y(1+O(y^{-2})),\qquad
h'(y)=\rho(1+O(y^{-2})).$$ Here and below the asymptotic estimates are only used for positive $y$ sufficiently large.

We record the consequence for an arbitrary compact interval $I=[u,v]$, $u<v$, even if its endpoints are initially negative. Let $u_k=h^k(u)$, $v_k=h^k(v)$. By the preceding divergence and monotonicity, there is some $K$ and a sufficiently large $Y>0$ with $u_K\ge Y$, such that $h(y)\ge (5/4)y$ for $y\ge Y$. Every orbit starting in $[u_K,v_K]$ then stays above $Y(5/4)^j$ after $j$ further steps. The factors $h(y)/(\rho y)$ and $h'(y)/\rho$ are positive and equal to $1+O(y^{-2})$. Their products along any of these orbits are bounded above and below by positive constants independently of the number of steps and the initial point, since $$\sum_{j\ge0}Y^{-2}(5/4)^{-2j}<\infty.$$ Using respectively the orbit and chain-rule products, and the mean-value theorem, we obtain $$v_k\asymp_I \rho^k,\qquad v_k-u_k\asymp_I \rho^k.
\tag{1}$$ In particular the interval length is at least a fixed positive multiple of its right endpoint for all sufficiently large $k$.

There is a compact nondegenerate interval $I_+\subset(-\infty,r)$, all of whose starting points converge. There is also a compact nondegenerate interval $I_-$ of nonconvergence. Indeed $g(0)=1,\ g(1)=0,\ g'(0)=0$, so the second iterate is smooth near $0$, fixes $0$, and has derivative zero there. A sufficiently small closed interval about $0$ is mapped into itself by $g^2$, with derivative bounded in absolute value by some constant less than one. Its even iterates tend to $0$ and odd iterates to $1$, so no point of this interval has a convergent sequence. The two intervals avoid poles and their forward orbits are defined. Since $g(h(y))=y$, preimages under $h^k$ preserve these membership and nonmembership properties. Thus $h^k(I_+)\subset M$ and $h^k(I_-)\subset\mathbb R\setminus M$.

For $R>0$, let $A(R)=\lambda(M\cap[0,R])$. Since the whole sufficiently negative half-line belongs to $M$, the symmetric density differs from $(1+A(R)/R)/2$ by $O(R^{-1})$. If its limit existed, there would be $d\in[0,1]$ with $A(R)=dR+o(R)$. For either family of intervals $[u_k,v_k]=h^k(I_\pm)$, estimate (1) would yield $$\frac{A(v_k)-A(u_k)}{v_k-u_k}
=d+\frac{o(v_k)+o(u_k)}{v_k-u_k}\longrightarrow d.$$ But the quotient is identically $1$ for the plus family and identically $0$ for the minus family, once both endpoints are positive. This contradiction proves the assertion. ◻

#### Remark.

The proof uses the classical attracting two-cycle, but the absence of the requested global density also relies on the summable distortion of the inverse branch near infinity. It neither relies on numerical experiments nor assigns a measure to a finite-resolution basin diagram.

# Related Work

Blanchard and Chamberland (Blanchard and Chamberland 2023) discuss the classical nonconvergent two-cycle. The author's 25 February 2026 comment on (Lviv Scottish Book 2025) specifically notes that this does not settle the asymptotic density asked here. The inverse-branch distortion estimate and conflicting interval densities address that question. Targeted searches of current literature and public proof archives found no earlier exact result; this is not an absolute priority claim.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; Astra 6.2 research agent developed the argument and checked the handwritten original and literature. This is an AI-generated mathematical note; no human verification or Lean certification is claimed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root mathematical and primary-source review passed on 27 December 2026: monotonicity on the negative tail, inverse-branch bijection and distortion, open two-cycle basin, measurability and the interval-density contradiction checked. No human peer or Lean review is claimed.


# References

Blanchard, Jeffrey D., and Marc Chamberland. 2023. "Newton's Method Without Division." *American Mathematical Monthly* 130 (7): 606--17. <https://doi.org/10.1080/00029890.2022.2093573>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.

Lviv Scottish Book. 2025. "Measure of Convergence of Iterated Sequences." MathOverflow, question 506432. <https://mathoverflow.net/questions/506432/measure-of-convergence-of-iterated-sequences>.
