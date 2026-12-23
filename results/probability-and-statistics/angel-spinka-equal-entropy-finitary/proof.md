# Original question

Angel and Spinka show that a stationary ergodic countable-state Markov chain with exponentially decaying return times is a finitary factor of an i.i.d. process, with an exponentially tailed window (Angel and Spinka 2021). In (Angel and Spinka 2021, sec. 3, Question 8, preprint p. 9) they ask whether the source can be chosen with *the same entropy* as the target while retaining the exponential tail. The source is not required to have a finite alphabet. We use $R$ for the coding radius: at the origin the value is determined once the input window $[-R,R]$ has been read, and $R$ is a stopping time for growing centered windows.



**Theorem 1**. *Suppose an i.i.d. process $X$ is mapped by a finitary factor onto a stationary irreducible finite-state Markov chain $Y$ of the same finite entropy rate. If $$\liminf_{n\to\infty}\frac{\mathbb E(R\wedge n)}{\sqrt n}=0,$$ then the one-site information of $X$ has finite variance and this equals the asymptotic informational variance of $Y$. In particular, if these variances are incompatible, the displayed liminf is strictly positive.*



The source may have a countable alphabet. For a standard Borel i.i.d. source, finite entropy forces its marginal to be purely atomic: positive nonatomic mass can be partitioned into arbitrarily many equal-mass pieces, making the entropies of finite partitions unbounded. Thus countable alphabets cover all finite-entropy i.i.d. sources in this setting.

# A cylinder comparison

Let $I_X=-\log\Pr(X_1,\ldots,X_n)$ and $I_Y=-\log\Pr(Y_1,\ldots,Y_n)$ denote the information of the realized input and output words. On a given positive-probability input $n$-cylinder, the output coordinate at $i$ is fixed if the stopped centered window lies within that cylinder, that is, if $R_i\le d_i=\min(i-1,n-i)$. Indeed the stopping-time decision and the stopped output are functions of the centered window of radius $d_i$. Let $U_n$ count the other sites. It is constant almost surely on the cylinder, and $$\label{eq:unknown}
 \mathbb E U_n
 =\sum_{i=1}^n\Pr(R>d_i)
 \le 2\sum_{j=0}^{n-1}\Pr(R>j)
 =2\mathbb E(R\wedge n).$$ Only shift equivariance and stationarity are used here; the radii need not be independent.

Write $\pi$ for the target stationary law, $P$ for its transition matrix, and $B$ for its state alphabet. For any admissible output completion $y'$ of the determined coordinates, its word mass differs from that of the realized $y$ in at most $2U_n$ transition factors and its initial factor. Let $L_0=\max_b|\log\pi(b)|$ and $L_1=\max_{P(b,c)>0}|\log P(b,c)|$. The ratio of the two masses is at most $\exp(L_0+2L_1 U_n)$; zero-mass completions can be omitted. There are at most $|B|^{U_n}$ completions. The input cylinder maps almost surely into their union, so pointwise $$I_Y-I_X\le L_0+(2L_1+\log|B|)U_n.$$ If $h$ is the common entropy rate, then $\mathbb E I_X=nh$ and $\mathbb E I_Y=(n-1)h+H(\pi)$. Taking the positive part, using $\mathbb E|D|=2\mathbb E D_+-\mathbb ED$ for $D=I_Y-I_X$, and applying <a href="#eq:unknown" data-reference-type="eqref" data-reference="eq:unknown">[eq:unknown]</a>, we obtain $$\label{eq:L1}
 \mathbb E|I_Y-I_X|\le C\bigl(1+\mathbb E(R\wedge n)\bigr).$$ The constant uses only the target. No information moment of the source beyond finite entropy entered this argument.

# The variance obstruction

Along a subsequence realizing the zero liminf, <a href="#eq:L1" data-reference-type="eqref" data-reference="eq:L1">[eq:L1]</a> shows that the two centered quantities divided by $\sqrt n$ differ by $o(1)$ in $L^1$. The finite-state Markov central limit theorem for the bounded transition information $-\log P(Y_i,Y_{i+1})$ gives $$\frac{I_Y-nh}{\sqrt n}\ \Longrightarrow\ N(0,\sigma_Y^2).$$ Here zero variance is allowed; the initial information term is bounded. The regenerative proof in Harvey and Peres (Harvey and Peres 2011, sec. 6, Lemma 12) applies to a finite irreducible chain.

Let $A=-\log\Pr(X_0)$ and $\varphi(t)=\mathbb E e^{it(A-h)}$. The limit for the input information along the same subsequence gives $\varphi(1/\sqrt n)^n\to e^{-\sigma_Y^2/2}>0$. Taking squared moduli yields bounded $n(1-|\varphi(1/\sqrt n)|^2)$. With $A'$ an independent copy of $A$, this is $$\mathbb E\left[n\bigl(1-\cos((A-A')/\sqrt n)\bigr)\right].$$ Fatou’s lemma gives $\mathbb E(A-A')^2<\infty$, hence $\mathbb E A^2<\infty$: restrict to an event $A'\le a_0$ of positive probability and consider $A\ge 2a_0$. The ordinary i.i.d. central limit theorem now identifies the same Gaussian along the subsequence with variance $\operatorname{Var} A$. This proves Theorem <a href="#thm:variance" data-reference-type="ref" data-reference="thm:variance">1</a>.

# A two-state counterexample

Let $\lambda=(1+\sqrt5)/2$ and $v=(\lambda,1)$. On states $\{0,1\}$ forbid the transition $1\to1$ and put $$P=\begin{pmatrix}\lambda^{-1}&\lambda^{-2}\\ 1&0\end{pmatrix}.$$ It is irreducible and aperiodic. Return time to $0$ is bounded, and return time to $1$ has a geometric tail. On allowed transitions $P(i,j)=v_j/(\lambda v_i)$. Thus every admissible word has probability $$\pi(y_1)\lambda^{1-n}\frac{v_{y_n}}{v_{y_1}}.$$ Its information is $n\log\lambda+O(1)$ uniformly, so $h=\log\lambda$ and $\sigma_Y^2=0$. Zero information variance for an i.i.d. source would make its marginal uniform on a finite support, requiring $h=\log m$ for an integer $m$. That is impossible since $1<\lambda<2$.

Consequently any equal-entropy finitary factor onto this chain must have $\liminf_n\mathbb E(R\wedge n)/\sqrt n>0$. If $\mathbb E\sqrt R<\infty$, dominated convergence using $(R\wedge n)/\sqrt n\le\sqrt R$ would give zero. Also a tail $o(n^{-1/2})$ would give zero by summation. In particular no exponential tail is possible. This is not a pointwise lower bound of order $n^{-1/2}$ at every time.

# Related work

Harvey and Peres (Harvey and Peres 2011, sec. 6, Theorem 15) already give the truncated-mean obstruction for two *finite*-alphabet Markov chains with different informational variances. It yields the finite-i.i.d.-source case of this witness directly. The cylinder comparison and the characteristic-function argument above remove the source alphabet and variance restrictions for a finite-state target. Gabor’s finite-state construction (Gabor 2024, Main Theorem) gives the complementary upper scale $O(n^{-1/2}(\log n)^C)$ for equal-entropy aperiodic finite-state processes. His later exponential-tail rigidity theorem (Gabor 2025, Theorem 1.2) treats fixed i.i.d. marginals on both sides and explicitly mentions the Angel–Spinka question. It does not exclude using a different i.i.d. source when the target is Markov rather than i.i.d.

# AI Usage

OpenAI Dot selected the zero-variance two-state witness and developed the cylinder-completion bound and the characteristic-function argument for countable sources. It checked the exact question and distinguished the finite-alphabet antecedent.

# AI Reviewers

An independent OpenAI review checked the exact unrestricted-source wording, the finite-alphabet prior, the transition-ratio estimate, and the subsequential central-limit and Fatou arguments.





Angel, Omer, and Yinon Spinka. 2021. “Markov Chains with Exponential Return Times Are Finitary.” *Ergodic Theory and Dynamical Systems* 41 (10): 2918–26. <https://doi.org/10.1017/etds.2020.100>.





Gabor, Uri. 2024. “Moment-Optimal Finitary Isomorphism for i.i.d. Processes of Equal Entropy.” arXiv:2412.15425. <https://arxiv.org/abs/2412.15425>.





———. 2025. “Moments of Finitary Factor Maps Between Bernoulli Processes.” arXiv:2509.06018. <https://arxiv.org/abs/2509.06018>.





Harvey, Nate, and Yuval Peres. 2011. “An Invariant of Finitary Codes with Finite Expected Square Root Coding Length.” *Ergodic Theory and Dynamical Systems* 31 (1): 77–90. <https://arxiv.org/abs/math/0309120>.




