# Proof

# Setup and results

Use the original model [@qs]: an initially uniform permutation of $n$ distinct keys, uniform pivot at each recursive subproblem of size $m$, and each pivot comparison wrong independently with probability $p$. Let $I=I(n,p)$ be the output inversion count.

::: theorem
**Theorem 1**. *For every fixed $s>0$, all three weak limits of $X_{n,p}=I/(n^2p)$ established in [@qs] (namely $p\to c>0$, $p\to0$ with $np\to\infty$, and $np\to\lambda>0$) also hold in absolute $s$-moments. For $s\ge1$ the convergence is in $W_s$.*
:::

::: theorem
**Theorem 2**. *Suppose $np\to0$ and set $a_n=2np\log n$. Then:*

-   *If $a_n\to\infty$, $2np\log(I/n)\Rightarrow-\operatorname{Exp}(1)$ (with $\log0=-\infty$).*

-   *If $a_n\to a\in(0,\infty)$, $\Pr(I=0)\to e^{-a}$, and, conditional on $I>0$, $\log I/\log n$ has limiting distribution function $(e^{-a(1-y)}-e^{-a})/(1-e^{-a})$ for $0<y<1$.*

-   *If $a_n\to0$, $\Pr(I=0)\to1$.*
:::

These answer Remarks 2.8 and 2.10 in the original manuscript. The previous weak limits and recursive toll are not new claims.

# All moments

At a node of size $m$ with $F$ erroneous comparisons, its inversion toll $T$ counts pairs separated by the partition (including the pivot). Every such inverted pair touches an erroneous item, so $T\le mF$; if $F=1$, $T$ is exactly the distance between the pivot and erroneous item in local sorted rank. The total $I$ is the sum of these tolls. In particular $I=0$ iff no error occurs.

Let $L,R$ be child sizes. As in [@qs Lemma 3.3], $\mathbb E(L^2+R^2)\le(2/3)m^2$: if $A$ is the uniform true number below the pivot, $\mathbb E(L\mid A)=p(m-1)+(1-2p)A$ and $\operatorname{Var}(L\mid A)=(m-1)p(1-p)$. Thus $\operatorname{Var}L\le(m^2-1)/12$ for $m\ge2$. Interpolation and Jensen's inequality yield, for $1<b\le2$, $\mathbb E(L^b+R^b)\le m^b(2/3)^{b-1}$. At depth $h$, with node sizes $M_v$, the sum $\sum_v(M_v/n)^b$ is bounded by one and has expectation at most $(2/3)^{(b-1)h}$.

Fix an integer $r\ge2$. Binomial factorial moments give $\|F\|_r\le C_r(mp+(mp)^{1/r})$. Apply conditional Minkowski at depth $h$ given all sizes, and then take the unconditional $L^r$ norm. The norm of the normalized depth toll is bounded by $$C_r\big[(2/3)^{h/r}+(np)^{1/r-1}(2/3)^{h/r^2}\big].$$ Both geometric series converge, uniformly whenever $np$ is bounded below. Hence $\sup\mathbb E|X_{n,p}|^r<\infty$ in each of the three regimes. Uniform integrability, using an integer moment larger than $s$, completes the first theorem.

# First erroneous partition

Process the maximum-size waiting node first, breaking ties deterministically. Let $M$ be the size of the first node with an erroneous comparison (zero if none). Reveal pivots and comparison marks only at processing; the original conditional uniform subproblem laws are unchanged. Before the first error the recursion is noiseless. For integer $1\le s\le n$, let $C_n(s)$ be the total number of comparisons in the ordinary noiseless tree at nodes of size at least $s$. Exactly $$\Pr(M<s)=\mathbb E(1-p)^{C_n(s)}.$$ All ancestors of such nodes have size at least $s$, which justifies the identity.

Set $t_m=(m-1)\mathbf 1_{\{m\ge s\}}$ and $F_m=\mathbb EC_m(s)$. Uniform pivot yields $$F_m=t_m+\frac2m\sum_{j=0}^{m-1}F_j
 =t_m+2(m+1)\sum_{j=1}^{m-1}\frac{t_j}{(j+1)(j+2)}.$$ Consequently $F_m=2m\log_+(m/s)+O(m)$ uniformly in $m,s$. The variance is uniformly $O(m^2)$ as well. Indeed, for $l+r=m-1$, the quantity $l\log_+(l/s)+r\log_+(r/s)$ differs from $(m-1)\log_+((m-1)/s)$ by at most $(m-1)\log2$ (binary entropy bound). Thus $\operatorname{Var}(F_L+F_R)\le C m^2$, and induction in the conditional variance recursion, using $\mathbb E(L^2+R^2)\le2m^2/3$, gives the bound.

Since $p(C_n(s)-F_n)=O_{L^1}(np)$ and $p^2 C_n(s)=O((np)^2)$ deterministically, the Lipschitz bound for the exponential on the negative half-line gives uniformly $$\Pr(M<s)=\exp(-2np\log(n/s))+O(np+(np)^2).$$ In particular $\Pr(M=0)=e^{-a_n}+o(1)$. When $a_n\to\infty$, taking $s=\lceil n e^{-t/(2np)}\rceil$ yields $2np\log(n/M)\Rightarrow\operatorname{Exp}(1)$. When $a_n\to a>0$, taking $s=\lceil n^y\rceil$ gives the claimed conditional distribution for $\log M/\log n$. In both cases $M\to\infty$ in probability conditional on an error.

# Transferring the limit to inversions

Conditional on the first error at size $m$, its number of failed comparisons is binomial conditioned to be positive, and is one with probability $1-O(mp)$, uniformly since $np\to0$. This conditioning does not bias the pivot; conditional on one error its target is uniform among the other ranks. The first toll divided by $M$ therefore converges to $|U-V|$, for independent uniform $U,V$ on $[0,1]$, jointly and independently of any convergent statistic of $M$.

After the first error, all waiting nodes have size at most $M$ and total size at most $n$. From the squared-size contraction the expected sum of squared descendant sizes in a tree started at $m$ is at most $3m^2$. Thus the conditional expected later toll is at most $3pnM$, since $\mathbb E T\le pm^2$ at each node. Markov's inequality shows that the later toll divided by $M$ tends to zero in probability. Earlier tolls vanish. Consequently $I/M\Rightarrow |U-V|$ conditional on an error. Its logarithm is tight, which transfers both logarithmic limits; the zero-error case is exact. No claim is made for persistent pairwise noise or the different mergesort question.

#### AI Usage.

OpenAI Dot derived the depth-moment argument, truncated-tree limit, and first-error transfer.

#### AI Reviewers.

Independent mathematical and source review checked the recursion, conditioning, and all stated regimes.
