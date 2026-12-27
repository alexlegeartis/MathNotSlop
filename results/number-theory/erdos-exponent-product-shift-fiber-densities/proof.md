::: slopquestion
For $d_0(n)=\prod_{p^a\Vert n}a$, do the integers $m$ with exactly $i$ preimages under $n\mapsto n+d_0(n)$ have natural densities summing to one, and is each density positive?
:::

Write $f(a)=\max(1,a)$ and $d_0(1)=1$. For every integer $s\ge1$, the function $d_0^s$ is the divisor sum of the nonnegative multiplicative function $g_s$ with $$g_s(p^a)=f(a)^s-f(a-1)^s,\quad a\ge1.$$ Since $g_s(p)=0$ and $g_s(p^a)\le a^s$, $$C_s=\sum_d g_s(d)/d<\infty,\qquad
 \sum_{n\le X}d_0(n)^s\le XC_s.$$ The convergence follows by the Euler product and $\sum_p p^{-2}<\infty$.

# The limiting law

Let independent $M_p$ be Haar-uniform $p$-adic integers, and set $D_k=\prod_p f(v_p(M_p-k))$ for $k\ge1$. Each is almost surely finite by the summability of prime-square probabilities, with a common distribution $D$ and $\mathbb E D^s=C_s$. For fixed $K$, the vector $(d_0(m-k))_{k=1}^K$ for uniformly sampled $K<m\le X$ converges in law to $(D_k)_{k=1}^K$. Indeed, restricting primes to $p\le P$ and capping exponents at $B$ gives a periodic CRT vector. The exceptional fraction per offset is at most $$\sum_{p>P}p^{-2}+O(\pi(\sqrt X)/X)
 +\sum_{p\le P}p^{-B}+O(\pi(P)/X).$$ The same bound without floor errors holds in the model. Let $X$ then $P,B$ tend to infinity.

Write $R(m)=\#\{n\ge1:n+d_0(n)=m\}$ and truncate its offsets at $K$. A discarded preimage has $d_0(n)>K$, and each $n$ contributes to just one target. The exceptional fraction is at most $C_sK^{-s}$. In the model the analogous event has probability at most $\sum_{k>K}\Pr(D=k)=\Pr(D>K)\le C_sK^{-s}$. Therefore $R(m)$ converges in law to $R=\sum_{k\ge1}\mathbf1_{\{D_k=k\}}$. The densities $\beta_i=\Pr(R=i)$ sum to one; $\mathbb E R=1$. Both tails satisfy $O_s(K^{-s})$ for each $s$, because $R>K$ requires a match at an offset larger than $K$. This also proves convergence of all fixed moments.

# Every multiplicity is attained with positive density

Fix $i\ge1$ and choose $i-1$ distinct squarefree integers $h\ge2$ in a set $H$. For $i=0$ use $H=\{1\}$. Fix $s>3$. Choose a large integer $R_0>\max H$ (and at least two), distinct private primes $q_h>R_0$, and prescribe $$M_{q_h}\equiv h+q_h^{b_h}\pmod{q_h^{b_h+1}},
 \quad b_h=h\ (h\ge2),\quad b_1=2.$$ For all $p\le R_0$ prescribe $M_p\equiv0\pmod{p^A}$ with $2^A>R_0$. These conditions form an event $E$ of positive probability. Unassigned primes remain independent and uniform.

For $1\le k\le R_0$, small-prime factors equal those of $k$; private primes contribute only at their intended offset. With conditional probability $1-o(1)$ as $R_0\to\infty$, no unassigned prime square divides any of these offsets: the failure probability is at most $R_0\sum_{p>R_0}p^{-2}=O(1/\log R_0)$ by the elementary prime-counting bound. Then $D_k=d_0(k)$ except at $h\in H$, where $D_h=b_hd_0(h)$. For $k>1$ we have $d_0(k)\le k^{2/3}<k$ since $a\le2^{2a/3}$ for $a\ge1$. The matches are exactly $1$ and $H$ if $i\ge1$, and none if $i=0$.

It remains to exclude every later match without invalidating the positive-probability event. For a uniform $p$-adic variable conditioned on a residue modulo $p^L$, the valuation of its difference from $k$ is fixed below $L$, or equals $L+G$ with $\Pr(G\ge j)=p^{-j}$. Hence the conditional moment of $f(v)^s$ is at most $C'_s L^s$, uniformly, with $C'_s=\mathbb E(1+G_2)^s$. The private primes thus contribute a combined conditional moment bounded by $$B=(C'_s)^{|H|}\prod_{h\in H}(b_h+1)^s$$ independent of the chosen primes and $A,R_0$. The unassigned primes contribute at most $C_s$. For small primes with $v_p(k)<A$, contributions are fixed; otherwise their moment is bounded by $C'_s f(v_p(k))^s$. For $k<2^A$ all small-prime valuations are fixed. By independence and Markov's inequality, the probability of some later match, given $E$, is at most $$BC_s\sum_{k>R_0}k^{-s/3}
 +BC_s(C'_s)^{\pi(R_0)}\sum_{k\ge2^A}k^{-s/3}.$$ First choose $R_0$ so that the initial bad-event probability and first tail are each below $1/4$. Then choose private primes and $A$ so that the second tail is below $1/4$. The conditional probability of exactly the intended matches is at least $1/4$. Thus every $\beta_i>0$, answering the entire linked question. The preceding barrier-density discussion in the original article is a different problem.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent developed the profinite model and private-prime construction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the primary question, conditional moment estimate, order of parameter choices, and distinction from the barrier problem.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
