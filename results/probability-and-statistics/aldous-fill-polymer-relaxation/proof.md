# Original question

Partition $n$ units into linear polymers. Each bond of a polymer breaks at rate $\beta>0$, and each unordered pair of polymers merges at rate $2/n$. Let $\lambda(M)$ be the spectral gap of this continuous-time chain on polymer sizes, and put $\tau=1/\lambda(M)$. In the notes linked from Aldous’s 2012 open-problems page (Aldous 2012), the known lower and upper bounds on $\tau$ when $\beta_n\sim b/n$ had orders $\sqrt n$ and $n$, respectively. The notes describe the typical split rate as order $n^{-1/2}$,

> “suggesting that the relaxation time should indeed be order $n^{1/2}$.” *[Aldous–Fill notes, §1, Remarks; printed p. 5](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf#page=4) (Aldous and Fill, n.d.)*

We determine the leading constant for this specific chain. We do not claim a total-variation mixing-time asymptotic or a result for all aggregation–fragmentation models.



**Theorem 1**. *Let $n\ge2$ and let $s\in(0,n)$ solve $s^2=\beta n(n-s)$. If $s+\beta n\ge2$, then $$\lambda(M)\ \ge\ \sqrt{\beta^2+4\beta}-\frac{13}{n}.$$ Along any sequence with $\min(s,n-s)\to\infty$, $\lambda(M)\sim\sqrt{\beta^2+4\beta}$. Thus $\tau\sim\sqrt n/(2\sqrt b)$ for $\beta_n\sim b/n$, and $\tau\to(\beta^2+4\beta)^{-1/2}$ at fixed $\beta>0$.*



# The cycle Dirichlet form

Use the Aldous–Fill construction (Aldous and Fill, n.d.). On a cycle of $n$ labelled edges, let a nonempty set $S$ record the marked cuts. At size $k=|S|$, mark an unmarked edge at rate $\beta$ and unmark a marked edge at rate $d_k=(k-1)/n$. The weight of a set $S$ is proportional to $(\beta n)^k/(k-1)!$, by detailed balance. Let $m(S)$ be the multiset of lengths of the blocks between cuts. Above a multiset $m$ with $k$ blocks there are $n(k-1)!/\prod_j m_j!$ cut sets. Indeed, count a marked starting edge and an ordered sequence of lengths, then divide by the $k$ choices of starting edge per set. Thus the push-forward of the reversible law is the polymer law, with weight proportional to $(\beta n)^k/\prod_j m_j!$.

Marking an edge inside a block gives exactly the desired fragmentation rates. For aggregation, condition on $m$ at stationarity and choose a uniform marked starting edge; the cyclic lengths in that rooted order are a uniform permutation of the multiset. Removing a uniform cut joins a pair of different lengths $i,j$ with probability $2m_i m_j/[k(k-1)]$, and a pair of equal lengths $i$ with probability $m_i(m_i-1)/[k(k-1)]$. The rate of removing some cut is $k(k-1)/n$. This gives rate $2/n$ per unordered pair, including when there are two cuts, both of which join the same pair of blocks.

For any polymer-size test $f$, the variance and Dirichlet energy of $f\circ m$ in the cut chain therefore equal those of $f$ in the polymer chain. This comparison uses stationary conditional jump rates, not a Markov property for the projected history. Every lifted test $f\circ m$ is invariant under cyclic rotation of the labels.

# Which spectral modes can contribute?

Let $V_k$ be the space of functions on $k$-subsets of the labels, with counting inner product. The up operator $U_k$ sums a function over immediate subsets of its argument; its adjoint $D_{k+1}$ sums over immediate supersets. Counting the two orders of addition and deletion gives $$D_{k+1}U_k-U_{k-1}D_k=(n-2k)I.$$ Thus $U_k$ is injective for $k<n/2$. For $j\le n/2$, write $H_j=\ker D_j$, with $H_0=V_0$. Its dimension is $\binom nj-\binom n{j-1}$, where the second term is zero for $j=0$. For $c\in H_j$, set $$H_c(S)=\sum_{\substack{T\subseteq S\\|T|=j}}c(T).$$ On layer $k$ this equals $U^{k-j}c/(k-j)!$. Iterating the commutator gives $DU^a c=a(n-2j-a+1)U^{a-1}c$. By adjointness this lift is injective in $c$ for $j\le k\le n-j$, and vanishes on higher layers. The degrees are mutually orthogonal: move the smaller power of $U$ across the layer inner product and use $\ker D_j$ for the larger degree. Their dimensions sum to $\binom nk$ on every layer, since $j$ ranges up to $\min(k,n-k)$. The argument also preserves orthogonality of basis vectors within each $H_j$. As the reversible weight is constant on each layer, the decomposition is orthogonal in stationarity.

For $c\in H_j$, summing $H_c$ over single additions yields $(n-k-j)H_c(S)$: the harmonic condition cancels the sums of new $j$-subsets, counting each existing subset $j$ times. Summing over deletions yields $(k-j)H_c(S)$. Consequently on $g(k)H_c(S)$ the generator acts on $g$ by $$\begin{split}
 L_jg(k)={}&\beta(n-k-j)g(k+1)+d_k(k-j)g(k-1)\\
 &-[\beta(n-k)+kd_k]g(k).
 \end{split}
 \tag{1}$$ The outside terms are zero at the block endpoints. For $j=1$, the coefficients $c(i)$ sum to zero. The cyclic average of $\sum_{i\in S}c(i)$ is zero on every layer. Every rotation-invariant test is therefore orthogonal to the entire degree-one block. Only the degree-zero block and the degrees $j\ge2$ enter the polymer comparison.

# A positive comparison function

For a matrix $L$ with nonnegative off-diagonal entries, $-Lh\ge a h$ for some $h>0$ implies that each real eigenvalue of $-L$ is at least $a$. Indeed, for an eigenvector $g$ choose a coordinate maximizing $|g(k)|/h(k)$ and switch its sign to be positive there. Bounding each neighbor by the same ratio gives the claim.

In (1) the diagonal is independent of $j$ and each off-diagonal decreases as $j$ increases. For $j\ge2$, it is thus enough to check $L_2$ on its full index range. Write it as $$B_k[g(k+1)-g(k)]+D_k'[g(k-1)-g(k)]-V_k'g(k),$$ where $B_k=\beta(n-k-2)$, $D_k'=(k-1)(k-2)/n$, and $V_k'=2\beta+2(k-1)/n$.

The degree-zero block is the size chain with birth rates $b_k=\beta(n-k)$ and death rates $a_k=k(k-1)/n$. For a nonconstant eigenfunction, take its differences $g(k)=f(k+1)-f(k)$. They form a nonzero eigenvector at the same eigenvalue, with difference operator $$Gg(k)=b_{k+1}g(k+1)+a_k g(k-1)-(b_k+a_{k+1})g(k).$$ This has the same difference-and-killing form with $B_k=\beta(n-k-1)$, $D_k'=k(k-1)/n$, and $V_k'=\beta+2k/n$, now on $1\le k\le n-1$. The outside coefficient is again zero at each endpoint.

Put $A=s+\beta n$, $h(k)=(k+A)^{-2}$, and $\delta=(k+A)^{-1}\le1/3$. For both operators, $$-\frac{Lh(k)}{h(k)}
 \ge V_k'+2\delta(B_k-D_k')-7\delta^2(B_k+D_k').
 \tag{2}$$ Here $L$ is $L_2$ or $G$; the bound follows from $1-(1+\delta)^{-2}\ge2\delta-3\delta^2$ and $1-(1-\delta)^{-2}\ge-2\delta-7\delta^2$. Using $s^2=\beta n(n-s)$, we have the simultaneous bounds $$\begin{split}
 V_k'&\ge\beta+2k/n-2/n,\\
 B_k-D_k'&\ge\beta(n-k)-k^2/n-2\beta
          =\frac{(s-k)(k+A)}{n}-2\beta,\\
 B_k+D_k'&\le(sA+k^2)/n\le(k+A)^2/n .
 \end{split}$$ Substitute into (2) and use $\beta/(k+A)\le1/n$. The result is $-Lh/h\ge\beta+2s/n-13/n$. The centered radial block and all higher contributing blocks satisfy this spectral lower bound. The cycle Dirichlet comparison then gives the same lower bound for $\lambda(M)$.

# A matching size test

The number $K$ of blocks has stationary weights $w_k$ with ratio $$\frac{w_{k+1}}{w_k}
   =\frac{\beta n(n-k)}{k(k+1)}.$$ Write $\ell=\min(s,n-s)\to\infty$ and $v=(2/s+1/(n-s))^{-1}$, so $\ell/3\le v\le\ell$. The logarithm of the ratio, extended to a real variable $x$, equals $-\log(1+1/s)$ at $x=s$, and has derivative $$-\frac{1}{n-x}-\frac{1}{x}-\frac{1}{x+1}.$$ On $|x-s|\le\ell/2$ the negative of this derivative is between positive constant multiples of $1/v$. At $x=s+u\sqrt v$ for bounded $u$, the log ratio is $-(x-s)/v+O(1/\ell)$, uniformly on bounded $u$-intervals. Summing these log ratios gives $w_{\lfloor s+u\sqrt v\rfloor}/w_{\lfloor s\rfloor}
 \to e^{-u^2/2}$ there.

The derivative bounds also give a Gaussian upper bound of the form $C\exp[-c(k-s)^2/v]$ for this weight ratio throughout $|k-s|\le\ell/2$, since the ratio crosses one within bounded distance of $s$. Beyond that interval the outward ratios are bounded by a fixed constant less than one by monotonicity, starting from weights $O(e^{-c'\ell})$. These bounds make the Riemann-sum limit valid with the first two moments: $\operatorname{Var} K\sim v$ and $\mathbb E K=s+o(\sqrt v)$. The Rayleigh quotient of the number of blocks is $$\frac{\beta(n-\mathbb E K)}{\operatorname{Var} K}
 \sim \frac{\beta(n-s)}{v}=\beta+\frac{2s}{n}.$$ This proves the upper bound with the same leading term. The additive $13/n$ error of the lower bound is negligible because $s\to\infty$.

# Related Work

Aldous and Fill introduced the cycle-cut construction for this model and used the number of blocks as a Rayleigh test (Aldous and Fill, n.d.). They obtained the fixed-parameter bounds and proposed the sparse order. Our comparison uses only stationary Dirichlet energies and obtains the sharp lower gap bound on the rotation-invariant subspace. The result concerns this specific polymer chain, not the broader family of models reviewed on Aldous’s problem page (Aldous 2012).

# AI Usage

OpenAI Dot developed the harmonic decomposition of the cycle comparison, found the positive comparison function, and derived the matching size-chain asymptotic and this note.

# AI Reviewers

A separate OpenAI research agent checked the original sparse-regime question, the stationary compression and harmonic blocks, the finite lower bound, and the stationary moment calculation.





Aldous, David. 2012. “Mixing Times for Coagulation-Fragmentation Processes.” Open problems in probability. <https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html>.





Aldous, David, and James Allen Fill. n.d. “A Special Aggregation-Fragmentation Process.” <https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf>.




