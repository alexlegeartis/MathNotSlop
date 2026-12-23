# The question and a counterexample

For a nonempty antichain $\mathcal A\subseteq 2^{[n]}$, let $p_j$ be its number of $j$-sets and $k=\lfloor |\mathcal A|^{-1}\sum_j j p_j\rfloor$. In Open Problem 9.12 of her 1999 thesis, §9.6, p. 191 (Lieby 1999), Lieby asks whether every non-flat antichain satisfies $$P(\mathcal A):=\sum_{j>k}(j-k)p_j \ \le\ \binom n{k+1}.$$ Here non-flat means that the sizes are not confined to two consecutive levels.

Take all 24-sets of $[43]$ omitting 43 and all its 19-sets containing 43. The shorter sets cannot lie inside the longer ones, so this is an antichain. The two parts have equal size $C=\binom{42}{24}=\binom{42}{18}$. Thus the mean is $21.5$, $k=21$, and $$\frac{P(\mathcal A)}{\binom{43}{22}}
 =\frac{3C}{\binom{43}{22}}
 =\frac{3\cdot21\cdot20\cdot19}{43\cdot23\cdot24}
 =\frac{1995}{1978}>1 .$$

# The sharp central-window maximum

Let $T(n,k)$ maximize $P$ over antichains with rounded-down mean $k$. Put $C_n=\binom n{\lfloor n/2\rfloor}$.



**Theorem 1**. *For any integer sequence with $(k_n-n/2)/\sqrt n\to\theta\in\mathbb R$, $$\frac{T(n,k_n)}{C_n\sqrt n}\longrightarrow
   \frac{M_+(\theta)M_-(\theta)}{M_+(\theta)+M_-(\theta)},
 \qquad M_\pm(\theta)=\max_{x\ge0}x e^{-2(\theta\pm x)^2}.$$ The same asymptotic holds if the families are required to be non-flat. The two maximizing arguments are $x_\pm=(\sqrt{\theta^2+1}\mp\theta)/2$. In particular at $\theta=0$ the constant is $1/(4\sqrt e)$.*





*Proof.* Write $k=k_n$ and $N=\sum_{j<k}(k-j)p_j$, so $0\le P-N<|\mathcal A|\le C_n$. The LYM inequality gives $\lambda_++\lambda_-\le1$, where $\lambda_+=\sum_{j>k}p_j/\binom nj$ and $\lambda_-=\sum_{j<k}p_j/\binom nj$. Set $$a_n=\max_{j>k}(j-k)\binom nj,\qquad b_n=\max_{j<k}(k-j)\binom nj .$$ Then $P\le a_n\lambda_+$ and $P-C_n\le N\le b_n\lambda_-$, so $$P\le\frac{a_n b_n}{a_n+b_n}+\frac{a_n}{a_n+b_n}C_n .$$ For bounded $u=(j-n/2)/\sqrt n$, Stirling’s formula gives $\binom nj/C_n=e^{-2u^2}(1+o(1))$ uniformly. For tail control, with $m=\lfloor n/2\rfloor$ and $j=m+s\ge m$, the ratio is $\prod_{i=1}^s (n-m-i+1)/(m+i)\le e^{-s(s-1)/n}$, with the left tail obtained by symmetry. This shows that multiplication by $|u-(k-n/2)/\sqrt n|$ still makes the tails uniformly negligible. Maximizing on the grid then gives $a_n/(C_n\sqrt n)\to M_+(\theta)$ and $b_n/(C_n\sqrt n)\to M_-(\theta)$. The maximizers follow by differentiation.

For the lower bound choose two ranks $j_+=k+d_+$, $j_-=k-d_-$, with positive integers $d_\pm/\sqrt n\to x_\pm$. Put $\gamma=M_-/(M_++M_-)$, $t=\lfloor\log_2 n\rfloor$, and order subsets of the first $t$ points by their binary values $\sum_{i\in S}2^{i-1}$. The first $\lfloor\gamma 2^t\rfloor$ subsets form a down-set $\mathcal D$. At the upper rank allow precisely the sets whose restriction to these points is in $\mathcal D$, and at the lower rank precisely those with restriction outside $\mathcal D$. Down-closure forbids inclusion of any lower set in an upper one.

A uniform $j$-set with $j=n/2+O(\sqrt n)$ has any given restriction $S$ with probability $$\frac{(j)_{|S|}(n-j)_{t-|S|}}{(n)_t}
 =2^{-t}\big(1+O(t/\sqrt n+t^2/n)\big),$$ uniformly in $S$, with falling factorials. This follows by dividing the factors by $n/2$ or $n$ and summing the logarithmic errors. Hence the two capacities $H_0,L_0$ are asymptotic to $\gamma\binom n{j_+}$, $(1-\gamma)\binom n{j_-}$, respectively. Let $b=\lfloor\min(H_0/d_-,L_0/d_+)\rfloor$. Keep $d_-b$ upper and $d_+b$ lower sets. The mean is exactly $k$, and the positive moment is $$d_-d_+b=\min\{d_+H_0,d_-L_0\}+O(n).$$ Both arguments of the minimum, divided by $C_n\sqrt n$, tend to $\gamma M_+=(1-\gamma)M_-$, the asserted constant. The gap between the two occupied ranks tends to infinity, ensuring non-flatness. ◻



# Scope

The refutation concerns the sufficient inequality proposed in Open Problem 9.12. It does not refute the Flat Antichain Conjecture, which Kisvölcsey proved (Kisvölcsey 2006). It is separate from Lieby’s Problem 9.10 on rank projections, treated in the corresponding [companion note](https://mathnotslop.github.io/notes/lieby-all-level-projection/). No smallest counterexample or exact finite maximum is asserted.

# AI Usage

OpenAI Dot located the original problem, developed the two-level counterexample and the matching asymptotic bounds, and drafted the note.

# AI Reviewers

An independent OpenAI Dot reviewer checked the original wording, the binomial comparison, the LYM upper bound, the uniform marker-count asymptotics, and the exact mean-balancing construction.





Kisvölcsey, Ákos. 2006. “Flattening Antichains.” *Combinatorica* 26 (1): 65–82. <https://doi.org/10.1007/s00493-006-0005-2>.





Lieby, Paulette. 1999. “Extremal Problems in Finite Sets.” PhD thesis, Northern Territory University. <https://doi.org/10.25913/5eb3640fbade3>.




