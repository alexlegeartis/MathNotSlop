# Original questions

An ordinary $m$-ary search tree contains only nonempty vertices. A clade is a vertex with fewer than $m$ children, and is maximal if it has no clade ancestor. Holmgren and Janson (Holmgren and Janson 2017) ask in Problem 11.4 how to compute its limiting proportion $P_{\mathrm{mc}}(m)$ for $m>2$: *Unfortunately, we do not know how to compute $P_{\mathrm{mc}}(m)$ for $m>2$, and we leave this as an open problem.* At the end of §10.1 they separately conjecture exponential decay in $k$ of the limiting fraction $P_k(m)$ of vertices whose nearest descendant leaf is at distance at least $k$. We use their established limiting probabilities, not a new limit theorem in the size of the tree.

# Maximal clades

For $n\ge0$ define $$q_n=\prod_{r=3}^{m}\frac{r}{r+n},\qquad
 u_n=\frac{2}{n+2},\qquad
 b_n=\prod_{r=2}^{m-1}\frac{r}{r+n}
       \prod_{r=1}^{m}\frac{r}{r+n}.$$ An empty product equals one.



**Theorem 1**. *For every integer $m\ge2$, $$\begin{aligned}
 P_{\mathrm{mc}}(m)&=\sum_{n\ge0}(-1)^n a_n\frac{1-b_{n+1}}{n+1},\\
 a_0&=1,\qquad
 a_n=\frac{u_n}{1-u_nq_n}
 \sum_{j=1}^{\min(m-1,n)}\binom{m-1}{j}q_{n-j}a_{n-j}.
 \end{aligned}$$ The series is absolutely convergent. The rational polynomials $H_N$ defined below give a rational upper bound $B_N$ with $$0\le B_N-P_{\mathrm{mc}}(m)\le\frac{m+1}{3}
          \left(\frac{2}{m+1}\right)^N.$$ Moreover $P_{\mathrm{mc}}(m)=2/m-8/m^2+O(m^{-3})$, and the unique maximizer among integers $m\ge2$ is $m=3$.*



#### Spine calculation.

In the continuous-time representation of (Holmgren and Janson 2017, sec. 7.2), a typical vertex begins to bear children after an age $S_0$ distributed as the sum of independent exponentials of rates $2,\ldots,m-1$. Its $m$ children’s additional delays $X_j$ are independent rate-one exponentials. Write $D=S_0+\max_j X_j$ for its last child birth age. The exponential order-statistic gaps have rates $m,m-1,\ldots,1$, so $\mathbb E e^{-nD}=b_n$.

For a spine ancestor, choose the label of the heir uniformly and tilt the ordinary joint clock law by $m e^{-S_0-X_{\mathrm{heir}}}$. The tilt splits: the fertility age becomes $S$ with rates $3,\ldots,m$, the heir’s delay $E$ has rate two, and other children’s delays remain independent rate-one exponentials. Independently for successive ancestors, put $Q=e^{-S}$, $U=e^{-E}$; their moments are $q_n,u_n$. The observation age $T$ of the marked vertex is an independent rate-one exponential (Holmgren and Janson 2017, Theorem 11.2 and §7.2).

For $x=e^{-T}$ and ancestor $i$ (nearest is $i=1$), set $W_i=U_i\prod_{j<i} Q_jU_j$. Its age past fertility at observation is $-\log(xW_i)$; it already has its heir. Thus all its other children are born with conditional probability $(1-xW_i)^{m-1}$. These conditional events use independent nonheir clocks. The marked vertex’s own clade probability is $r_m(x)=\Pr(e^{-D}<x)$, independently of those clocks. Because $e^{-T}$ is uniform on $[0,1]$, $$
 P_{\mathrm{mc}}(m)=\int_0^1r_m(x)h_m(x)\,dx,\qquad
 h_m(x)=\mathbb E\prod_{i\ge1}(1-xW_i)^{m-1}.$$ The infinite product here is the decreasing limit of finite probabilities.

#### Exact evaluation.

On functions of $x$ use the operator $\mathcal K f(x)=\mathbb E[(1-xU)^{m-1}f(xUQ)]$. The first-ancestor decomposition gives $h_m=\mathcal K h_m$; $H_N=\mathcal K^N1$ uses only $N$ ancestors. The two rational identities needed to compute its integral are $$\mathcal K x^n
 =\sum_{j=0}^{m-1}(-1)^j\binom{m-1}{j}u_{n+j}q_n x^{n+j},
 \qquad
 \int_0^1x^n r_m(x)\,dx=\frac{1-b_{n+1}}{n+1}.$$ The second identity follows by integrating from $e^{-D}$ to $1$. Define $$B_N=\int_0^1 r_m(x)H_N(x)\,dx.$$ The product bound $1-\prod_j(1-z_j)\le\sum_j z_j$ and the identity $\mathbb E W_i=u_1(u_1q_1)^{i-1}$ give $$0\le H_N(x)-h_m(x)
 \le(m-1)x u_1\frac{(u_1q_1)^N}{1-u_1q_1}.$$ Integrating and using $u_1q_1=2/(m+1)$ proves the rational error estimate.

The sums $E_1+\cdots+E_i$ are rate-two Poisson arrival times and $W_i\le e^{-(E_1+\cdots+E_i)}$. Thus for $a\ge0$, $$\mathbb E e^{a\sum_i W_i}
 \le\exp\left(2\int_0^1\frac{e^{ay}-1}{y}\,dy\right)<\infty .$$ This exponential moment dominates the finite products uniformly on any complex disk, and their pathwise limits are uniform on compact sets by summability of $W_i$. The expected limit $h_m$ is therefore entire. Comparing coefficients of $h_m=\mathcal K h_m$ gives $h_m(x)=\sum_n(-1)^na_nx^n$ with the stated recurrence, and termwise integration proves the series.

#### Large arity and the maximizer.

With $x$ uniform and independent, let $Y=xU_1$ and $V=(1-Y)^{m-1}$. The density of $Y$ is $2(1-y)$, so $\mathbb E V=2/(m+1)$, $\mathbb E(YV)=2/((m+1)(m+2))$, and $\mathbb E(Y^2V)=O(m^{-3})$. Ignoring ancestor factors after the second costs at most $$(m-1)\mathbb E(YV)q_1 u_1\,\frac{u_1q_1}{1-u_1q_1}
 =O(m^{-3}).$$ In the second factor $(1-YQ_1U_2)^{m-1}$, Taylor’s quadratic remainder costs at most $\binom{m-1}{2}\mathbb E(Y^2V)q_2u_2=O(m^{-3})$. Consequently $$\int_0^1h_m(x)\,dx
 =\frac2{m+1}
  -\frac{4(m-1)}{(m+1)^2(m+2)}+O(m^{-3}).$$ Since $1-h_m(x)\le 2(m+1)x/3$, the term subtracted in the ancestral product integral by the marked vertex’s clade condition differs from $b_1=2/[m(m+1)]$ by at most $(m+1)b_2/3=O(m^{-3})$. This yields the stated expansion.

For $m=2$, the series gives $h_2(x)=e^{-2x}$ and recovers the known $(1-e^{-2})/4$. For $m\ge8$, the first ancestor alone gives $P_{\mathrm{mc}}(m)\le2/(m+1)\le2/9$. The five rational ranges below, rounded outwards from the bound with $N=16$, finish the comparison: $$\begin{array}{c|rrrrr}
 m&3&4&5&6&7\\ \hline
 10^8\,\text{lower}&23597168&22469316&20780676&19112129&17602391\\
 10^8\,\text{upper}&23599204&22469389&20780681&19112130&17602392
\end{array}$$

# Exponential protection



**Theorem 2**. *For fixed $m\ge2$ and every $k\ge1$, let $L_m=2\prod_{r=2}^{m-1}r/(r-\tfrac12)$. Then $$\frac12(2mL_m)^{-2k}\le P_k(m)
 \le\left(\frac{m}{(m-1)(m+1)}\right)^k.$$*



By (Holmgren and Janson 2017, sec. 10.1), $P_k(m)$ is the chance that the initial root is $k$-protected at an independent rate-one exponential age. On this event the first-born line exists at least $k$ steps. The birth time of its $k$th vertex is a sum of $k$ independent copies of $S_0+\min_j X_j$, whose Laplace transform at 1 is $m/((m-1)(m+1))$. This gives the upper bound. Conversely all $m^k$ potential depth-$k$ vertices being born suffices. For each labeled path the birth time has exponential moment at $1/2$ equal to $L_m^k$. A union bound shows all paths are present by age $2k\log(2mL_m)$ with probability at least $1-2^{-k}$. The observation age exceeds that time independently with probability $(2mL_m)^{-2k}$. We do not determine the sharp decay exponent in $k$.

# Related Work

Holmgren and Janson supply the limiting sin-tree law and the binary clade computation. Durand and François’s binary value and the subsequent binary fluctuation work are discussed in (Holmgren and Janson 2017; Janson 2015). Bóna and Pittel established the exponential result for binary search trees (Bóna and Pittel 2014). Here the new calculation is the multiplicative operator for all ancestral clocks, with a geometric evaluation error, and the protection estimates for all arities. We make no claim about fluctuations of the maximal-clade count for $m>2$.

# AI Usage

OpenAI Dot developed the multiplicative renewal formula, its rational enclosure and large-arity expansion, and the two branching-path estimates for protection. It checked the source formulations and evaluated the finite rational intervals.

# AI Reviewers

An independent OpenAI agent checked the original scope, ancestral clock tilt, convergence, asymptotic coefficients and protection inequalities, and separately replayed the exact rational interval calculation.





Bóna, Miklós, and Boris Pittel. 2014. “On a Random Search Tree: Asymptotic Enumeration of Vertices by Distance from Leaves.” arXiv:1412.2796. <https://arxiv.org/abs/1412.2796>.





Holmgren, Cecilia, and Svante Janson. 2017. “Fringe Trees, Crump–Mode–Jagers Branching Processes and $m$-Ary Search Trees.” *Probability Surveys* 14: 53–154. <https://doi.org/10.1214/16-PS272>.





Janson, Svante. 2015. “Maximal Clades in Random Binary Search Trees.” *Electronic Journal of Combinatorics* 22 (1). <https://arxiv.org/abs/1408.6337>.




