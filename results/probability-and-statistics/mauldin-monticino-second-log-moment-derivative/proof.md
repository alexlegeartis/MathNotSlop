# Source and setting

In the dyadic random distribution construction of (Mauldin and Monticino 1995), independently over binary tree nodes $b$, a random pair $W_{b,0},W_{b,1}=1-W_{b,0}$ splits the parent interval mass. Their Theorem 4.2 (p. 223) assumes a uniform gap $a>0$ in both expected logarithms, $\mathbb E\log W_{b,i}\le-\log 2-a$, and uniformly bounded fourth logarithmic moments. It proves that at every fixed point the distribution function has derivative zero almost surely. They ask whether second moments suffice. The prose unambiguously specifies bounded second moments, although the displayed even-moment upper bound in the original printing is negative. We answer the nonvacuous intended question. Their Example 4.6 already shows that mean drift alone fails.

Put $Z_{b,i}=-\log W_{b,i}\ge0$, with $+\infty$ permitted in the truncated condition. The associated probability measure $\mu$ is the pushforward of the consistent binary cylinder probabilities.

<div class="theorem">

**Theorem 1**. *Assume that for some $L<\infty,c>0$, $$\inf_{b,i}\mathbb E\min(Z_{b,i},L)\ge\log 2+c.$$ Then for every fixed $x\in[0,1]$ and $0<d<c$, almost surely $$\mu([x-r,x+r]\cap[0,1])=O_x(r^{1+d/\log 2})
 \quad (r\downarrow0).$$ In particular the derivative is zero at $x$ (one-sided at endpoints), and the lower local dimension is at least $1+c/\log 2$.*

</div>

<div class="proof">

*Proof.* With $U=\min(Z,L)$, the elementary inequality $e^{-tU}\le1-tU+t^2U^2/2$ gives $$\mathbb E e^{-tZ}\le\exp(-t(\log2+c)+t^2L^2/2).$$ Choose $t>0$ with $tL^2/2<(c-d)/2$. For any deterministic depth-$n$ word $b$, the corresponding cylinder mass $M_b$ is a product of independent weights along its path. Thus $$\Pr(M_b\ge e^{-n(\log 2+d)})\le e^{-nt(c-d)/2}$$ by applying Markov’s inequality to $M_b^t$. At level $n$ at most four closed dyadic cells meet $[x-2^{-n},x+2^{-n}]$. Their words are deterministic for fixed $x$. A union bound and Borel–Cantelli show that their masses are eventually at most $e^{-n(\log2+d)}$. The pushforward measure of the interval is bounded by the sum of those cylinder masses, including dyadic endpoints without ambiguity. Interpolating between dyadic radii gives the asserted bound. Countably many choices $d\uparrow c$ give the lower local dimension. The argument does not assert simultaneity over all $x$. ◻

</div>

If all expected logs have gap $a$ and the nonnegative logs are uniformly integrable, for each $c<a$ choose $L$ so that $\sup\mathbb E[Z\mathbf1_{Z>L}]<a-c$. Bounded second moments ensure this by $\mathbb E[Z\mathbf1_{Z>L}]\le\sup\mathbb E Z^2/L$. Even bounded variances and finite (not uniformly bounded) means $m\ge m_0=\log2+a$ suffice: rescale $Y=(m_0/m)Z\le Z$, for which $\mathbb EY=m_0$ and $\mathbb EY^2\le m_0^2+\sup\operatorname{Var}Z$. Therefore the conjectured second moment replacement holds, with lower local dimension at least $1+a/\log2$.

Sharpness of the exponent follows by taking independent weights $q$ or $1-q$ equiprobably, where $q(1-q)=\tfrac14e^{-2a}$. The strong law along the all-left path gives $-\log M_{0^n}/(n\log2)\to1+a/\log2$. These cylinder masses equal the endpoint interval masses almost surely (dyadic endpoint atoms vanish as the weights are uniformly less than one). This precludes a larger universal exponent.

# Sharp uniform tail envelope

For a nonincreasing tail envelope $T(t)\to0$ on $[0,\infty)$, integrability of $T$ plus uniform domination of the eventual logarithmic tails implies uniform integrability, because $$\mathbb E[Z\mathbf1_{Z>L}]\le LT(L)+\int_L^\infty T(t)\,dt\to0.$$ If instead $\int_0^\infty T(t)\,dt=\infty$, we construct a counterexample even with uniformly bounded first moments and any given positive drift gap $a$. Replace $T$ by its right-continuous minorant with the same integral, if needed. Put $m_0=\log2+a$. Choose $q>1/2$ with $z_1=-\log(1-q)>m_0$ and $z_0=-\log q<m_0$. Fix $M>\max(z_0,z_1,m_0)$. Choose positive summable $p_n\to0$ small enough that $$p_n\le T(M),\quad (1-p_n)z_1\ge m_0,\quad
 (1-p_n)z_0+p_n M<m_0 .$$ The integral of $\min(p_n,T(t))$ over $[M,\infty)$ diverges. Select finite $L_n>M$ satisfying $$(1-p_n)z_0+p_nM+\int_M^{L_n}\min(p_n,T(t))\,dt=m_0.$$ Define $Z_n$ with ordinary atom at $z_0$ of probability $1-p_n$ and rare component (subprobability $p_n$) having survival function $p_n$ below $M$, $\min(p_n,T(t))$ on $[M,L_n)$, zero at and above $L_n$. This is a legitimate distribution with $\mathbb E Z_n=m_0$. Independently at level $n$ take left weight $e^{-Z_n}$ and right $1-e^{-Z_n}$. The opposite log lies in $[0,z_1]$ with expectation at least $(1-p_n)z_1\ge m_0$. Both log means are bounded and both tails are bounded by $T$ for $t\ge M$.

Along the all-left path rare events occur only finitely often almost surely by summability. Hence its depth-$n$ cylinder mass is eventually $C(\omega)q^n$, with $C(\omega)>0$. Since $2q>1$, $$\frac{\mu([0,2^{-n}])}{2^{-n}}\ge C(\omega)(2q)^n\longrightarrow\infty.$$ Alternatively favor the digit of any predetermined nondyadic branch at each of its nodes instead of the left digit. The containing cell lies within $2^{-n}$ of that fixed interior point, so the symmetric upper derivative is infinite there as well. This proves sharpness of the integral tail-envelope condition as a universal sufficient assumption. It does not assert a necessary condition for each individual random rescaling model.

# AI Usage

OpenAI Dot screened the historical conjecture and developed the truncated-moment exponential estimate, sharp exponent and nonintegrable-envelope counterexample; Example 4.6 of the source is credited.

# AI Reviewers

The root independently checked the primary statement, the path product and union bound, bounded variance argument and the arbitrary tail-envelope construction. No human peer review or formal verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-mm" class="csl-entry">

Mauldin, R. Daniel, and Michael G. Monticino. 1995. “Randomly Generated Distributions.” *Israel Journal of Mathematics* 91: 215–37. <https://doi.org/10.1007/BF02761647>.

</div>

</div>
