# The question

Let $G$ be a compact connected group with Haar probability measure $m$. Write a probability measure as $\mu=\lambda+p\,m$, with $\lambda$ singular and $p\ge0$, and let $p^\downarrow$ be the nonincreasing rearrangement of $p$ on $(0,1)$. Write $$B(\mu)=\int_0^1 (1-\cos\pi u)p^\downarrow(u)\,du.$$ Major and Shlosman's equation (3.8) [@major1979 pp. 146, 148] gives the inequality below in the commutative case and explicitly asks whether it holds for arbitrary compact connected groups.

::: theorem
**Theorem 1**. *For probability measures $\mu_1,\ldots,\mu_n$ on $G$, suppose $i<j$ and $\mu_i=p_i m$, $\mu_j=p_jm$ with $p_i,p_j\in L^2(m)$. Their ordered convolution has a continuous density $q_n$ satisfying $$\|q_n-1\|_\infty\le\|p_i-1\|_2\|p_j-1\|_2
 \prod_{k\ne i,j}(1-B(\mu_k)).$$ In fact, for every nontrivial irreducible unitary representation $\pi$, $$\left\|\int_G\pi(g)\,d\mu(g)\right\|_{\rm op}\le 1-B(\mu).$$*
:::

# Convolution majorization by the circle

The trivial group is immediate. Otherwise Haar measure is atomless: a point mass would by invariance force the group finite, and any positive atom of a finite Radon measure on a compact Hausdorff space is concentrated at a point. Let $\mathbb T=\mathbb R/\mathbb Z$ with normalized measure. For a measurable set $A\subset G$, let $A^*$ be the centered arc of measure $m(A)$; for a nonnegative function $f$, let $f^*$ be its equimeasurable symmetric decreasing rearrangement on $\mathbb T$. Use $*$ for group convolution and $\star$ for circle convolution.

Tao's truncated convolution theorem [@tao2011 Theorem 2] states that if $a=m(A)$, $b=m(B)$ and $0\le t\le\min(a,b)$, then $$\int_G\min(1_A*1_B,t)\,dm\ge t\min(a+b-t,1).$$ It applies to measurable sets by inner regular approximation. The centered arcs attain equality, as is seen from their overlap: for $(a+b-1)_+<s<\min(a,b)$ the measure of points with overlap greater than $s$ is $a+b-2s$. For smaller $s\ge0$ below the positive minimum that measure is $1$, and above the maximum it is $0$.

The ordinary integrals of both convolutions equal $ab$, so for every $t\ge0$ their positive-part integrals satisfy $$\int_G(1_A*1_B-t)_+\,dm
 \le\int_{\mathbb T}(1_{A^*}\star1_{B^*}-t)_+.$$ For $t>\min(a,b)$ both integrals vanish. On either atomless probability space the largest integral of $v\ge0$ over a set of measure $u$ is $\inf_{t\ge0}(ut+\int(v-t)_+)$. This follows by taking an upper level set and an appropriate subset of its boundary level. Consequently, for any measurable $D\subset G$, $$\int_D 1_A*1_B\,dm\le
 \int_{D^*}1_{A^*}\star1_{B^*}.$$ Integrating over the levels of two nonnegative functions yields the same inequality with $1_A,1_B$ replaced by $f,g$.

Write $f\prec F$ when its upper-set integrals are bounded by those of a symmetric decreasing $F$ on the circle and their total integrals are equal. If $f\prec F$ and $g\prec H$, then $$f*g\prec F\star H.\label{eq:maj}$$ Indeed, the preceding inequality bounds each upper-set integral by $\int_{D^*} f^*\star g^*$. Circle convolution of symmetric decreasing functions is symmetric decreasing, by the arc overlap calculation and layer cake. Integrating against the symmetric decreasing test $g^*\star1_{D^*}$ therefore allows replacing $f^*$ by $F$, using upper-set domination. Replacing $g^*$ by $H$ in the same way gives the claim. The argument also covers integrable functions by monotone approximation. Upper-set domination implies $L^2$ norm domination by convexity, for instance by integrating the corresponding positive-part inequalities in $t$.

# Sharp Fourier estimate

Fix a set $A$ of measure $a$ and write $f=1_A$, $\widetilde f(g)=f(g^{-1})$. For each integer $\ell\ge1$, [\[eq:maj\]](#eq:maj){reference-type="eqref" reference="eq:maj"} gives $$(f*\widetilde f)^{*\ell}\prec (1_{A^*})^{\star 2\ell}.$$ With $\widehat f(\pi)=\int f(g)\pi(g)\,dm(g)$, convolution corresponds to ordered matrix multiplication and inversion of a real function gives the adjoint Fourier coefficient. Peter--Weyl Parseval, removing the identical trivial-representation term $a^{4\ell}$ on both sides, implies for every nontrivial $\pi$ $$\begin{aligned}
 \|\widehat f(\pi)\|_{\rm op}^{4\ell}
 &\le \sum_{k\in\mathbb Z\setminus\{0\}}
 \left|\frac{\sin(\pi k a)}{\pi k}\right|^{4\ell}.
\end{aligned}$$ Here the squared Hilbert--Schmidt norm of $(\widehat f(\pi)\widehat f(\pi)^*)^\ell$ dominates the displayed operator-norm power; the Parseval dimension weight is at least one. For $\theta\in[0,\pi]$, $|\sin(k\theta)|\le |k|\sin\theta$ by the elementary geometric sum. The sequence of arc Fourier coefficients belongs to $\ell^2$, so taking $4\ell$-th roots and sending $\ell\to\infty$ gives $$\|\widehat{1_A}(\pi)\|_{\rm op}\le \frac{\sin(\pi a)}{\pi}.$$ The endpoint cases $a=0,1$ are immediate.

Layer cake and the triangle inequality now yield $$\|\widehat p(\pi)\|_{\rm op}\le
 \int_0^\infty\frac{\sin(\pi m\{p>s\})}{\pi}\,ds
 =\int_0^1p^\downarrow(u)\cos(\pi u)\,du.$$ For the equality, integrate $\cos(\pi u)$ on the interval $0<u<m\{p>s\}$ and use Fubini; absolute integrability follows from $p\in L^1$. Adding the singular contribution, at most $\lambda(G)=1-\int p\,dm$, proves the Fourier estimate.

# The ordered convolution

On mean-zero $L^2(G)$, either left or right convolution with $\mu_k$ has operator norm at most $1-B(\mu_k)$ by Peter--Weyl and the Hilbert--Schmidt product inequality. Split the ordered product just after the $i$th measure. The two factors have $L^2$ densities $h_1,h_2$, since each contains one prescribed $L^2$ factor and convolution by probability measures preserves $L^2$. The Fourier estimate yields $$\begin{aligned}
 \|h_1-1\|_2&\le\|p_i-1\|_2\prod_{k<i}(1-B(\mu_k)),\\
 \|h_2-1\|_2&\le\|p_j-1\|_2\prod_{k>i,\,k\ne j}(1-B(\mu_k)).
\end{aligned}$$ Their convolution is continuous by strong continuity of translations on $L^2$. Since $q_n-1=(h_1-1)*(h_2-1)$, pointwise Cauchy--Schwarz proves the theorem. No commutation of measures is needed.

The Fourier constant is sharp in the universal class: on the circle take a symmetric decreasing density and place the singular mass at the identity, so the first character attains the bound. This sharpness and the commutative estimate were already established by Major and Shlosman. Our contribution is the extension to all compact connected groups. The key truncated convolution inequality is due to Tao; related rearrangement inequalities for compact connected abelian groups appear in [@christ2018].

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the reduction from the original question to the sharp truncated convolution theorem, using convolution powers and Fourier rearrangement.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the primary statement, all noncommutative convolution steps, the exact Fourier constants, and the singular-measure and ordered-product arguments.
