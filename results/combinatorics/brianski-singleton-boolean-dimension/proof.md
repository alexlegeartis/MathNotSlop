# Original question

Question 2 of (Briański et al. 2023, sec. 6) asks:

> What is the order of magnitude of $\operatorname{bdim}(1,\mathcal B_n)$?

Here $\mathcal B_n$ is the poset of all subsets of $[n]$. The parameter is the smallest positive $d$ for which there are $d$ total orders $L_i$ on these subsets and one Boolean function $\phi$ such that $$\phi\bigl([\{x\}\le_{L_i} A]_{i=1}^d\bigr)=[x\in A]
 \qquad(x\in[n],\ A\subseteq[n]).$$ Total orders need not extend inclusion, and comparisons are non-strict. The same question appeared in the published article (Briański et al. 2025). We answer the quoted interrogative; the separate comparison with $\operatorname{bdim}(\mathcal B_n)$ is not addressed.

# Result



**Theorem 1**. *As $n\to\infty$, $$\frac{n}{\log_2(n+1)}
 \ \le\ \operatorname{bdim}(1,\mathcal B_n)
 \ \le\ \left\lceil\frac{n}{\log_2 n-3}\right\rceil
          +O(\log\log n)$$ with the upper bound for sufficiently large $n$. In particular $\operatorname{bdim}(1,\mathcal B_n)\sim n/\log_2 n$. The same bounds hold for the smallest number of maximal chains whose symmetric-difference sum is the entire Boolean cube.*





*Proof.* For the dimension lower bound, each order gives only $n+1$ possible sets of singletons lying at or below $A$. The vector of these cuts must distinguish all $2^n$ choices of $A$, since the decoder recovers every membership bit. For the chain lower bound, the sum of $d$ chains has at most $(n+1)^d$ elements.

#### The Fourier moment of a random chain.

Use the group $G=\mathbb F_2^n$ with addition given by symmetric difference. For a uniform random permutation let $\mu$ be the uniform probability measure on its $n+1$ prefix sets. For a fixed character indexed by a nonempty $S\subseteq[n]$, put $s=|S|$, $r=s+1$, $M=n-s$ and $N=n+1$. The gaps $G_0,\dots,G_s$ between, before and after the $s$ marked letters form a uniform weak composition of $M$ into $r$ parts. In gap $j$, the $G_j+1$ prefix cuts have character value $(-1)^j$, so $$\widehat\mu(S)=N^{-1}\sum_{j=0}^s(-1)^j(G_j+1).$$ The composition moments are $$\mathbb E G_i=M/r,\quad
 \mathbb E[G_i(G_i-1)]=\frac{2M(M-1)}{r(r+1)},\quad
 \mathbb E[G_iG_j]=\frac{M(M-1)}{r(r+1)}\quad (i\ne j).$$ They follow by replacing the corresponding factors $(1-z)^{-1}$ in the coefficient formula for the number of compositions by $z(1-z)^{-2}$ or $2z^2(1-z)^{-3}$. Thus the difference of the diagonal and off-diagonal covariance entries is $MN/[r(r+1)]$. Their row sums are zero because the total is fixed. With $e=\sum_{j=0}^s(-1)^j$, this gives $$\tau_s:=\mathbb E\big|\widehat\mu(S)\big|^2
  = \frac{M}{N(r+1)}\left(1-\frac{e^2}{r^2}\right)+\frac{e^2}{r^2}
  =
  \begin{cases}
  (n-s)/((n+1)(s+2)),&s\text{ odd},\\
  (n-s+1)/((n+1)(s+1)),&s\text{ even}.
  \end{cases}$$ In particular $\tau_s\le\min(1/3,1/(s+1))$.

#### Almost all points are covered.

Put $L=\log_2 n$ and $d=\lceil n/(L-3)\rceil$. Convolve the measures on $d$ independent random chains, and let $g$ be the resulting density with respect to the uniform probability on $G$. By Parseval and independence, the expected mean-square error from density one is $$\sum_{s=1}^n \binom ns \tau_s^d \ \le\ 3\cdot 2^{-d}.$$ Indeed, for $s\le n/L^2$, the binomial sum is $2^{O(n\log L/L^2)}=2^{o(d)}$, and $\tau_s\le1/3$. For $n/L^2<s<n/4$, the binomial sum is at most $2^{n H_2(1/4)}$, where $H_2(1/4)<1$ is binary entropy, and $\tau_s^d\le (L^2/n)^d=2^{-n+o(n)}$. Each range gives at most $2^{-d}$ for large $n$. For $s\ge n/4$, the estimate is $2^n(4/n)^d\le2^{-d}$ by the choice of $d$. At each point missed by the sum of the chains, $g=0$. Some choice of the chains therefore has missing fraction at most $3\cdot 2^{-d}$.

#### Every point is covered after a few more chains.

If the present complement is $H\subseteq G$ with density $\eta$, the average over $x\in G$ of $|H\cap(H+x)|/|G|$ is $\eta^2$. Choose $x$ attaining at most this average. Every $x$ belongs to a maximal chain, and that chain also contains $0$. Adding it to the sum enlarges the sum to contain both the old sum and its translate by $x$; the missing fraction thus drops to at most $\eta^2$. After $t$ further chains it is at most $(3\cdot 2^{-d})^{2^t}$. Choosing $t=O(\log\log n)$ makes this less than $2^{-n}$, hence zero.

#### Encoding by total orders.

For each non-singleton target $A$ (including the empty set), choose one representation as a symmetric difference of prefixes, one per chain. In the order corresponding to a chain, put the singleton elements in its permutation order and insert $A$ immediately after the associated prefix, using any order among targets assigned the same cut. The comparison bits against $\{x\}$ then record membership of $x$ among the selected prefixes; their parity is $[x\in A]$.

Add two orders in which all non-singletons precede all singletons, and the singletons occur in opposite orders. For the pair $(\{x\},A)$ the extra bits are $00$ for non-singleton $A$, $11$ for $A=\{x\}$, and $01$ or $10$ for any other singleton. The decoder uses parity on $00$, accepts on $11$, and rejects otherwise. The two additional orders do not change the stated error term. ◻



# Related work

The lower bound and the singleton relaxation are already in (Briański et al. 2023; 2025, sec. 6). Ordinary dimension for singletons versus a fixed layer is a different problem (Kierstead 1996). Hodor and Sordyl (Hodor and Sordyl 2025) study *local* dimension on singleton-versus-subset posets, for which the cost of a family of partial extensions is the maximum number containing any one element. Here the cost is the number of total orders and the decoder may be any Boolean function. We make no claim about the order of the unrestricted Boolean dimension.

# AI Usage

OpenAI Dot developed the maximal-chain sumset construction, computed its Fourier second moment, and wrote the translate-completion and Boolean-decoding proofs.

# AI Reviewers

A separate OpenAI Dot reasoning pass checked the exact primary question, the composition moment and Fourier estimates, the complement-squaring step, and the decoding of singleton and non-singleton targets.





Briański, Marcin, Jędrzej Hodor, Hoang La, Piotr Micek, and Katzper Michno. 2023. “Boolean Dimension of a Boolean Lattice.” <https://arxiv.org/pdf/2307.16671v1>.





———. 2025. “Boolean Dimension of a Boolean Lattice.” *Order* 42: 25–36. <https://doi.org/10.1007/s11083-024-09666-w>.





Hodor, Jędrzej, and Jakub Sordyl. 2025. “Local Dimension of a Boolean Lattice.” <https://arxiv.org/abs/2512.10413>.





Kierstead, Henry A. 1996. “On the Order Dimension of 1-Sets Versus $k$-Sets.” *Journal of Combinatorial Theory, Series A* 73 (2): 219–28. <https://doi.org/10.1016/S0097-3165(96)80003-3>.




