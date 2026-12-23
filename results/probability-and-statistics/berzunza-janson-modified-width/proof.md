# Original questions

For an ordinary offspring law $p$ and a root offspring law $p^0$, let $T_n^{p,p^0}$ be the modified Galton–Watson tree conditioned to have $n$ vertices. Its width $W$ is the maximum size of a generation. Berzunza Ojeda and Janson prove a distributional limit of $W/\sqrt n$, convergence of the first moment and boundedness of the second, under criticality and finite variance for $p$ and finite variance for $p^0$. They ask:

> Problem 9.3 asks whether $\mathbb E W(T_n^{p,p^0})^r=O(n^{r/2})$ for every $r>0$. Problem 9.4 asks whether the root variance condition is really needed in Theorem 9.2. *Berzunza Ojeda and Janson: [2020 preprint, §9](https://arxiv.org/pdf/2009.00572v1) and [journal, p. 387](https://uu.diva-portal.org/smash/get/diva2%3A1719602/FULLTEXT01.pdf).*



**Theorem 1**. *Assume that $p$ is critical and has finite positive variance $\sigma^2$, and that the root offspring $D$ has finite first moment. Then, for all admissible $n$ and $x\ge0$, $$\mathbb P\{W(T_n^{p,p^0})\ge x\}\le C e^{-c x^2/n}$$ with $c,C>0$ depending only on the two laws. In particular $W(T_n^{p,p^0})/\sqrt n$ converges in law and in all positive moments to the original limit $\frac{\sigma}{2}\sup_{x\ge0} L_e(x)$, where $L_e$ is standard Brownian-excursion local time.*



# Proof of the bound

Write $m=n-1$. Given root degree $d$, explore the $d$ branches together in breadth-first order. The queue is $d+S_j$, where $S_j=\sum_{i\le j}X_i$, and $X_i$ are independent with law $\xi-1$, $\xi\sim p$, before size conditioning. Total forest size $m$ means $S_m=-d$ and $d+S_j>0$ for $j<m$. At the beginning of each generation, the queue size equals that generation’s size.

For a list of total $-d$, let $A$ be the largest negative sum over a cyclic consecutive arc of length at most $m$. This is invariant under rotation, and bounds the largest queue: each $d+S_j=-(S_m-S_j)$ is a negative suffix sum. By the cycle lemma exactly $d$ of the $m$ starting positions give a valid forest excursion. The joint law of the increments with endpoint $S_m=-d$ is rotation invariant. Consequently, for $x>1$, $$\mathbb P\{W\ge x,\,|T|=n,\,D=d\}
 \le p^0_d\,\frac d m\,\mathbb P\{S_m=-d,\ A\ge x\}.
 \tag{1}$$ Without restriction on $A$ this is an equality for the size probability. Starting positions, not distinct rotated words, are counted, so periodic lists cause no exception.

Put $L=\max_{j\le m}|S_j|$. Every nonwrapping negative sum is at most $2L$, and every wrapping one is at most $d+2L\le3L$. Thus $A\ge x$ forces either a prefix sum at most $-x/3$, or a prefix sum at least $x/3$, in which case the corresponding suffix has sum at most $-x/3$ because $S_m=-d$. Split the increment list into two fixed halves. Any such prefix or suffix splits into at most two prefixes or suffixes of its halves. Thus one of four half-tests, a negative prefix or suffix of either half, must reach $-x/6$.

For a block of length $\ell$, its negative-prefix maximum has tail at most $e^{-c_0 y^2/\ell}$ at $0\le y\le\ell$. Indeed $X_i\ge-1$, $E X_i=0$ and $E X_i^2<\infty$ give $E e^{-\theta X_i}\le e^{C_0\theta^2}$ for $0\le\theta\le1$ by Taylor’s inequality. Apply the exponential maximal inequality with $\theta$ proportional to $y/\ell$. For $y>\ell$ the event is impossible. Reversal gives the same suffix bound. Each half-test uses only one half, and, given that half, imposing $S_m=-d$ costs at most $C/\sqrt m$ by the uniform lattice local central limit theorem applied to the other half. Consequently, uniformly in $d\ge1$, $$\mathbb P\{S_m=-d,\ A\ge x\}\le
     C m^{-1/2}e^{-c x^2/m}.$$ Summing (1) gives at most $C m^{-3/2} E D\,e^{-c x^2/m}$.

For the denominator let $h$ be the gcd of the positive ordinary offspring values. Since $p(0)>0$, the increment endpoint must satisfy $S_m\equiv-m\bmod h$. In each root-degree residue class with positive support above zero, choose one fixed degree $d$ of positive probability. For large $m\equiv d\bmod h$, the lattice local central limit theorem gives $\mathbb P(S_m=-d)\ge c/\sqrt m$. The exact size formula from (1) then gives $\mathbb P(|T|=n)\ge c' m^{-3/2}$ for all large admissible $n$, since there are only finitely many classes. Division proves the bound; small $n$ and $x\le1$ are absorbed into $C$. If $D=0$ almost surely only $n=1$ is possible. The original Theorem 9.1 (Berzunza Ojeda and Janson 2022) gives profile convergence under a finite first root moment. Taking its supremum gives the stated weak width limit, and the bound gives uniform integrability of every positive power.

# Why a root assumption cannot be omitted altogether

Take ordinary offspring $0,2$ with probabilities $1/2,1/2$, and put $p^0(d_j)=2^{-j}$ at rapidly increasing positive even integers $d_j$. Write $m_j=2\lceil d_j^2/(2j^2)\rceil$. Choose $d_j$ recursively so large that $d_j\le m_j/4$, $d_j>m_{j-1}+1$, and $$2^{-j}d_j e^{-C_1j^2}
 \ge j^2\left(1+\sum_{i<j}2^{-i}d_i\right)$$ for a sufficiently large fixed $C_1$. For the simple symmetric increment walk at even $m,d$, with $0\le d\le m/4$, the binomial mass at $-d$ is bounded above by $C/\sqrt m$ and below by $c m^{-1/2}e^{-C'd^2/m}$. For the latter bound, compare to the central binomial mass: the logarithm of the ratio, a product of $(m/2-i+1)/(m/2+i)$ for $1\le i\le d/2$, is at least $-C'd^2/m$.

At size $m_j+1$, all larger supported degrees are impossible, and the exact size formula weights degree $d$ in proportion to $p^0_d d\,\mathbb P(S_{m_j}=-d)$. Thus the chosen degree $d_j$ wins against the total weight of the earlier ones by a factor at least of order $j^2$. Its conditional probability tends to one. The width is at least the root offspring, and $d_j/\sqrt{m_j+1}\sim j$, so the normalized width diverges along these sizes in probability. This example has infinite root mean; it does not assert that a finite mean is individually necessary for every root law.

# Related work and scope

The ordinary-root sub-Gaussian bound and its queue, cyclic-rotation and split-bridge method are due to Addario-Berry, Devroye and Janson (Addario-Berry, Devroye, and Janson 2013). The change here is to keep the exact forest rotation factor $d/m$ and use a joint endpoint and excursion bound uniform in all $d$; the root degrees can then be mixed using only $\sum d p^0_d$. The weak width limit is already a consequence of the finite-mean profile theorem in (Berzunza Ojeda and Janson 2022).

# AI Usage

OpenAI Dot adapted the ordinary queue argument to a forest with a random number of branches, found the four-window endpoint estimate, and constructed the infinite-mean example. No simulation or formal proof checker was used.

# AI Reviewers

An independent OpenAI review checked the exact original wording, breadth-first forest representation, cyclic-arc reduction and local limit estimates, root mixture and lattice denominator, and the infinite-mean example.





Addario-Berry, Louigi, Luc Devroye, and Svante Janson. 2013. “Sub-Gaussian Tail Bounds for the Width and Height of Conditioned Galton–Watson Trees.” *The Annals of Probability* 41 (2): 1072–87. <https://doi.org/10.1214/12-AOP758>.





Berzunza Ojeda, Gabriel, and Svante Janson. 2022. “The Distance Profile of Rooted and Unrooted Simply Generated Trees.” *Combinatorics, Probability and Computing* 31: 368–410. <https://doi.org/10.1017/S0963548321000304>.




