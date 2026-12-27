# Order of the exponential totient and variable-support density (2004)

We determine the maximal order, average order and every fixed moment of the nonmultiplicative exponential totient. We also obtain exact limiting relative and absolute pair densities for exponentially coprime integers when the common prime support is allowed to vary. This resolves two questions of Tóth from 2004.

Integers are exponentially coprime when their prime supports coincide and at each common prime their positive exponents are relatively prime. Let $\phi_e(n)$ count $1<m<n$ exponentially coprime to $n>1$, with $\phi_e(1)=1$. This is the literal strict definition in ; the adjacent prime-power identity suggests an inclusive convention $m\le n$. The two differ only when $n>1$ is squarefree; we treat both.

<div class="theorem">

As $X\to\infty$, $$\log\max_{n\le X}(1+\phi_e(n))
 \sim (\log2)\frac{\log X}{\log\log X}.$$ In the strict convention the minimum for $n>1$ is zero, attained precisely at squarefree integers; in the inclusive convention it is one.

</div>

<div class="proof">

*Proof.* Put $L=\log X$ and fix $0<\alpha<1$. The choices of exponents for an integer $m\le n\le X$ on primes at most $L^\alpha$ are bounded by $(1+L/\log2)^{L^\alpha}$. On the remaining $s$ primes the exponents sum to at most $K=\lfloor L/(\alpha\log L)\rfloor$. There are $\binom Ks\le2^K$ positive ordered compositions of total at most $K$. Ignoring coprimality conditions therefore bounds the logarithm by $(\log 2)L/(\alpha\log L)+O(L^\alpha\log L)$ uniformly. Let $\alpha\uparrow1$.

For the lower bound take $K=\lfloor (L-3\log2)/\log(2L)\rfloor$, $s=\lfloor K/2\rfloor$. The prime number theorem supplies $s$ primes $p_j\in[L,2L]$ for all large $X$. Put $$A=\left\lfloor\frac{L-\sum_j\log p_j}{\log2}\right\rfloor,\quad
 n=2^A\prod_jp_j.$$ Then $A>0$, $L-\log2<\log n\le L$. All integers $m=2\prod_jp_j^{c_j}$ with $c_j\ge1,\sum_jc_j\le K$ have the required coprime exponents and $m<n$. They number $\binom Ks$, whose logarithm is $K\log2+O(\log K)$. The minimum statement follows because the radical itself is a proper smaller eligible integer precisely when $n$ is not squarefree. ◻

</div>

# Limiting moments

Write $n=ru_0$ with squarefree $r=\operatorname{rad}(n)$; potential smaller integers $m_i=ru_i$ satisfy $1\le u_i<u_0$. Define $h=\operatorname{rad}(u_0u_1\cdots u_k)$. The exact restrictions are $h\mid r$ and $$\gcd(1+v_p(u_0),1+v_p(u_i))=1
 \quad\text{for all }p,\ i=1,\ldots,k.
 \tag{C}$$ The density of squarefree multiples of fixed squarefree $h$ is $\zeta(2)^{-1}\prod_{p\mid h}(p+1)^{-1}$, by the Chinese remainder theorem and the squarefree sieve. For each fixed tuple, their count up to $X/u_0$, divided by $X$, tends to that density divided by $u_0$. It is bounded by $1/(u_0h)$.

For any fixed tuple length $\ell$ and $\varepsilon>0$, the multiplicative series gives $$\sum_{u_1,\ldots,u_\ell\le U}\frac1{\operatorname{rad}(u_1\cdots u_\ell)}
 \le U^{\ell\varepsilon}
 \prod_p\left[1+\frac{(1-p^{-\varepsilon})^{-\ell}-1}{p}\right].$$ The product converges, its remainder being $O_{\ell,\varepsilon}(p^{-1-\varepsilon})$. On the dyadic range $U/2<u_0\le U$ with all $u_i\le u_0$, the weights $1/(u_0h)$ therefore have sum $O(U^{\ell\varepsilon-1})$, summable for $\varepsilon<1/\ell$. Dominated convergence proves, for each fixed integer $k\ge1$, $$\lim_{X\to\infty}\frac1X\sum_{n\le X}\phi_e(n)^k
 =\frac1{\zeta(2)}
 \sum_{\substack{u_0\ge1,\ 1\le u_i<u_0\\\text{(C)}}}
 \frac1{u_0}\prod_{p\mid u_0\cdots u_k}\frac1{p+1}.$$ For inclusive counts use $u_i\le u_0$. The $n=1$ convention does not affect the limit. The mean is positive (use $u_0=2,u_1=1$). A limiting distribution exists too: for fixed $u_0$ every possible value depends on finitely many prime divisibility conditions on the squarefree radical; these patterns have densities. The tail $u_0>U$ is uniformly bounded in relative count by $\sum_{u_0>U}(u_0\operatorname{rad}u_0)^{-1}\to0$. The strict distribution has mass $1/\zeta(2)$ at zero.

# Variable prime support

Write a pair as $n=ru,m=rv$ with $r$ its common squarefree radical, $h=\operatorname{rad}(uv)$ and $M=\max(u,v)$. Thus $h\mid r\le X/M$. Define $$B=\frac1{\zeta(2)}\sum_{u,v\ge1}\frac1M\prod_{p\mid uv}\frac1{p+1},
\quad
 B'=\frac1{\zeta(2)}\sum_{\substack{u,v\ge1\\
 \gcd(1+v_p(u),1+v_p(v))=1\ \forall p}}
 \frac1M\prod_{p\mid uv}\frac1{p+1}.$$ Both converge absolutely by the dyadic estimate with $\ell=2$. The same squarefree count and dominated convergence show that same-support ordered pairs number $BX+o(X)$, and exponentially coprime ordered pairs number $B'X+o(X)$. The relative density is $B'/B\in(0,1)$, since the tuple $(1,1)$ contributes to both but $(2,2)$ only to $B$. The absolute density among all ordered pairs tends to zero, with the displayed linear asymptotic.

If only the cardinality $R\ge1$ of the common support is fixed, both counts instead are asymptotic to the count of squarefree integers with $R$ prime factors, $$S_R(X)\sim \frac{X(\log\log X)^{R-1}}{(R-1)!\log X},$$ by Landau’s classical fixed-prime-count asymptotic. Indeed $(u,v)=(1,1)$ gives these diagonal pairs. For the other tuples $h>1$. The tail $M>X^{1/6}$ is $O(X^{1-\delta})$ for some $\delta>0$, by the dyadic bound. For $M\le X^{1/6}$, write $r=hw$, squarefree $w$ coprime to $h$, with $j=R-\omega(h)\le R-1$ prime factors and $w\le Y=X/(Mh)\ge\sqrt X$. If $j\ge1$, Landau’s upper bound gives $O_R(X(1+\log\log X)^{R-2}/(Mh\log X))$ choices; their sum is $o(S_R(X))$ by summability. If $j=0$ there is at most one choice per tuple, hence at most $X^{1/3}$. This also covers $R=1$. The relative density for fixed cardinality with variable primes thus tends to one, unlike the fixed-support value $\zeta(2)^{-R}$ of .

# Related work and scope

The earlier multiplicative exponential totient has different maximal-order and average-order theory; it is not the function requested in . The fixed-prime support density was already obtained by Tóth ; the new radical summation over variable support resolves that paper’s question. Classical squarefree and Landau estimates are used as standard ingredients. A current screen found no matching resolution of these two specific questions.

## AI Usage

OpenAI Dot derived the prime-composition lower and upper bounds, radical parameterization, summable Euler majorant, and exact density formulas.

## AI Reviewers

Independent OpenAI Dot review checked both original papers, their distinct definitions, the uniform maximal-order bound and the moment and fixed-cardinality density arguments.

[Complete PDF](note.pdf) · [TeX source](note.tex) · [References](refs.bib).
