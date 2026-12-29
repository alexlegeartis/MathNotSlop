# Gaussian limits of random graph bipartition landscapes (1998)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Angel and Zissimopoulos conjectured in 1998 that random graph bipartition landscapes under single-vertex flips are not asymptotically Gaussian. For independent identically distributed edge weights of mean $\mu$ and positive finite variance, we prove the exact opposite at the exceptional imbalance coefficient $\alpha=\mu/4$: the limiting cost law is Gaussian precisely at this coefficient. At every other fixed coefficient it is the convolution of a Gaussian law and a scaled centered chi-square law with one degree of freedom. We derive the limits both for the jointly averaged cost and for the empirical cost distribution of a random fixed instance, with explicit variances in the symmetric and ordered-weight models. Only a second weight moment is required.

## The question

Angel and Zissimopoulos [Angel–Zissimopoulos (1998), pp. 232, 242–243](https://cgi.di.uoa.gr/~vassilis/PAPERS/AC_GBP_TCS.pdf) consider random graph bipartitioning under single-vertex changes (FLIP). Let $X$ be a real random variable with mean $\mu$ and variance $0<\sigma^2<\infty$. On the vertex set $[n]=\{1,\ldots,n\}$, weights are independent copies of $X$, either indexed by unordered pairs, with $X_{ij}=X_{ji}$ (the symmetric model), or indexed by ordered pairs $i\ne j$ (the ordered model). For a uniformly random subset $A$ of $[n]$, independent of the weights, the cost is
$$
 C(A)=\sum_{i\in A,\ j\notin A}X_{ij}+\alpha(2|A|-n)^2.
$$
Here $\alpha$ is a fixed imbalance penalty. The marginal distribution of the cost is what the authors call the landscape distribution. Their conclusion conjectures nonnormality and singles out the case $\alpha=0$. We answer the marginal question for all fixed $\alpha$ (including the nonnegative penalties of the original model). No claim about the full field of costs or about a search trajectory is needed.

Write $\mathbb E_A$ and $\operatorname{Var}_A$ for expectation and variance over the uniform subset, keeping the weights fixed, and $\mathbb E$ and $\operatorname{Var}$ for joint expectation and variance. Set $h=\alpha-\mu/4$ and let $G,Z$ be independent standard normal variables.

## Main result

**Theorem.**
In either model, as $n\to\infty$,
$$
 \frac{C(A)-\mathbb EC(A)}n\ \Rightarrow\
 \frac{\sigma}{2}G+h(Z^2-1). \tag{1}
$$
The conditional empirical distribution satisfies
$$
 \mathcal L_A\left(\frac{C(A)-m_n}n\right)
 \xrightarrow{\mathrm{weakly\ in\ probability}}
 \mathcal L\{\sigma\sqrt\gamma\,G+h(Z^2-1)\}, \tag{2}
$$
where $m_n=\mathbb E_A C(A)$ and $\gamma=1/8$ in the symmetric model, $3/16$ in the ordered model. For every bounded continuous test function, convergence of its conditional integral holds in $L^2$. The exact conditional means are
$$
 m_n=\tfrac12\sum_{i<j}X_{ij}+\alpha n
 \quad\text{(symmetric)},\qquad
 m_n=\tfrac14\sum_{i\ne j}X_{ij}+\alpha n
 \quad\text{(ordered)}.
$$
Moreover,
$$
 \frac{\operatorname{Var}(C(A))}{n^2}\to \sigma^2/4+2h^2,\qquad
 \frac{\operatorname{Var}_A(C(A))}{n^2}
 \xrightarrow{\mathbb P}\gamma\sigma^2+2h^2. \tag{3}
$$
Consequently the limits after centering and division by the corresponding standard deviations are Gaussian if and only if $\alpha=\mu/4$.


At $\alpha=0$, the limit is non-Gaussian when the weights are nonnegative and nondegenerate, but Gaussian when $\mu=0$. The exceptional value $\mu/4$ was already identified as the maximizer of the averaged autocorrelation coefficient in [Angel–Zissimopoulos (1998), Theorem 2](https://cgi.di.uoa.gr/~vassilis/PAPERS/AC_GBP_TCS.pdf); the theorem here characterizes the distribution, not the autocorrelation.

## Jointly averaged law

Let $\epsilon_i=1$ for $i\in A$ and $-1$ otherwise, so that the $\epsilon_i$ are independent symmetric signs. Put $S_n=\sum_i\epsilon_i$ and $M_n=|A|(n-|A|)=(n^2-S_n^2)/4$. Conditional on $A$, the $M_n$ crossing weights are independent copies of $X$ in either model. Define
$$
 W_n=\frac1n\left(\sum_{i\in A,j\notin A}X_{ij}-\mu M_n\right).
$$
Since $\mathbb E S_n^2=n$, the cost identity gives
$$
 \frac{C(A)-\mathbb EC(A)}n
 = W_n+h(S_n^2/n-1),\qquad
 \mathbb EC(A)=\mu n(n-1)/4+\alpha n. \tag{4}
$$
Let $\phi(u)=\mathbb E e^{iu(X-\mu)}$. The finite variance implies
$\log\phi(u)=-\sigma^2u^2/2+o(u^2)$ as $u\to0$, using the continuous logarithm near $\phi(0)=1$. By the central limit theorem $S_n/\sqrt n\Rightarrow Z$, so $M_n/n^2\to1/4$ in probability. For fixed $t$,
$$
 \mathbb E(e^{itW_n}\mid A)
 =\phi(t/n)^{M_n}\longrightarrow e^{-\sigma^2t^2/8}
$$
in probability and in $L^1$, because the modulus is bounded by one. Multiplying by $e^{isS_n/\sqrt n}$ and taking expectations proves joint convergence of $(W_n,S_n/\sqrt n)$ to $(\sigma G/2,Z)$ with independent coordinates. Equation (4) proves (1).

The raw weight noise has conditional mean zero and variance $\sigma^2M_n$. Using $\mathbb E S_n^4=3n^2-2n$ we obtain
$$
 \operatorname{Var}(C(A))=\sigma^2 n(n-1)/4+2h^2n(n-1).
$$
This is the finite averaged variance already given in [Angel–Zissimopoulos (1998), Lemma 5](https://cgi.di.uoa.gr/~vassilis/PAPERS/AC_GBP_TCS.pdf) in equivalent notation, and proves the first limit in (3).

## Conditional empirical law

Take a fixed number $r\ge2$ of independent uniform subsets, all evaluated on the same weight array. Write $\epsilon^a$ for their sign vectors and $S_n^a$ for the sign sums. An independent weight index $e$ is an unordered pair in the symmetric model, or an ordered pair in the ordered model. Its crossing indicator is respectively
$$
 c_{\{i,j\}}(\epsilon)=(1-\epsilon_i\epsilon_j)/2,\qquad
 c_{(i,j)}(\epsilon)=(1+\epsilon_i)(1-\epsilon_j)/4.
$$
Put $q=\mathbb E_A c_e$, which equals $1/2$ or $1/4$, and $u_e^a=c_e(\epsilon^a)-q$. There are respectively $n(n-1)/2$ or $n(n-1)$ independent weight indices. Since $\sum_e c_e=M_n$, we have $m_n=q\sum_e X_e+\alpha n$ and
$$
 \frac{C(A^a)-m_n}n=V_n^a+h((S_n^a)^2/n-1),
 \qquad
 V_n^a=\frac1n\sum_e u_e^a(X_e-\mu). \tag{5}
$$
For each pair of replica indices $a,b$,
$$
 \frac1{n^2}\sum_e u_e^a u_e^b
 \xrightarrow{\mathbb P}
 \gamma\mathbf 1_{\{a=b\}}. \tag{6}
$$
Indeed, the summands are bounded, and those supported on disjoint vertex pairs are independent. At most $O(n^3)$ pairs of summands share a vertex, so the normalized variance is $O(n^{-1})$. A summand has expectation $q(1-q)$ if $a=b$ and zero otherwise. The number of independent weight indices divided by $n^2$ tends respectively to $1/2$ or $1$, giving $\gamma=1/8$ or $3/16$.

Conditional on all sign vectors, the joint characteristic function of the $V_n^a$ at fixed real $t_1,\ldots,t_r$ is
$$
 \prod_e\phi\left(n^{-1}\sum_a t_a u_e^a\right).
$$
Each argument is $O(n^{-1})$, uniformly in the sign vectors. The sum of their squares is bounded by a constant depending only on the $t_a$ and $r$, and converges in probability by (6) to $\gamma\sum_a t_a^2$. Thus the total remainder in the expansion of the logarithm is uniformly $o(1)$, and the product converges in probability and in $L^1$ to
$\exp(-\sigma^2\gamma\sum_a t_a^2/2)$.
Multiplying by the characteristic function factors of the normalized sign sums and using the independent sign central limit theorems proves that the pairs $(V_n^a,S_n^a/\sqrt n)$ converge jointly to independent pairs $(\sigma\sqrt\gamma\,G_a,Z_a)$, all $2r$ normal variables independent. Equation (5) now yields independent copies of the limit in (2).

To see why this proves conditional convergence, fix a bounded continuous real test function $f$. Let
$$
 F_n=\mathbb E_A f((C(A)-m_n)/n),\qquad
 L=\sigma\sqrt\gamma\,G+h(Z^2-1).
$$
By the one-replica limit, $\mathbb EF_n\to\mathbb E f(L)$. The second moment $\mathbb EF_n^2$ equals the joint expectation of the product of $f$ for two replicas with the same weights. Their independent limiting laws imply $\mathbb EF_n^2\to(\mathbb Ef(L))^2$. Hence $F_n\to\mathbb Ef(L)$ in $L^2$. A countable bounded convergence-determining family, with summable positive weights on its discrepancies, also gives convergence in probability for a metric inducing weak convergence of probability measures.

## Conditional variance and normality

Distinct nonconstant sign monomials of degree at most two are orthogonal with respect to the uniform subset. In the symmetric model,
$$
 C-m_n=\sum_{i<j}(2\alpha-X_{ij}/2)\epsilon_i\epsilon_j.
$$
The weak law of large numbers for integrable squared coefficients gives $n^{-2}\operatorname{Var}_A C\to2h^2+\sigma^2/8$ in probability.

In the ordered model, set $d_i=\sum_{j\ne i}(X_{ij}-X_{ji})$. The corresponding expansion is
$$
 C-m_n=\tfrac14\sum_i d_i\epsilon_i+
 \sum_{i<j}(2\alpha-(X_{ij}+X_{ji})/4)\epsilon_i\epsilon_j.
$$
The squared pair coefficients are independent integrable variables indexed by unordered pairs. Their sum divided by $n^2$ converges in probability to $2h^2+\sigma^2/16$. The linear part contributes $\sigma^2/8$, as we now show:
$$
 n^{-2}\sum_i d_i^2\xrightarrow{\mathbb P}2\sigma^2. \tag{7}
$$
For $i<j$ put $D_{ij}=X_{ij}-X_{ji}$, independent symmetric centered variables with variance $2\sigma^2$. Let $B$ be the oriented incidence matrix of the complete graph, one column $e_i-e_j$ for each $i<j$, where $e_i$ denotes a standard coordinate vector. Then $d=BD$. At a fixed truncation level $K>0$, set $D^{(K)}_{ij}=D_{ij}\mathbf1_{\{|D_{ij}|\le K\}}$. The entries remain centered and have variance $\tau_K^2\to2\sigma^2$. We have
$$
 \mathbb E\|BD^{(K)}\|^2
 =\tau_K^2\operatorname{tr}(B^\mathsf TB)
 =\tau_K^2 n(n-1).
$$
The variance of this quadratic form is $O_K(n^3)$. Indeed the diagonal terms give $O_K(n^2)$; the nonzero off-diagonal entries of $B^\mathsf TB$ have magnitude one and correspond to pairs of edges sharing a vertex, of which there are $O(n^3)$. Different cross-products of centered independent entries are uncorrelated, as are diagonal terms and cross-products. Truncation makes all fourth moments finite. Thus $n^{-2}\|BD^{(K)}\|^2\to\tau_K^2$ in $L^2$. Furthermore
$$
 n^{-2}\mathbb E\|B(D-D^{(K)})\|^2
 =(1-1/n)\mathbb E[D_{12}^2\mathbf1_{\{|D_{12}|>K\}}]\longrightarrow0
$$
uniformly in $n$ as $K\to\infty$. The triangle inequality and Markov's inequality, first choosing large $K$ and then taking $n\to\infty$, give $n^{-1}\|BD\|\to\sqrt{2}\sigma$ in probability. This proves (7) and the remaining variance limit in (3).

Both limiting variances are strictly positive. Ordinary Slutsky's theorem handles the jointly averaged normalization. For conditional normalization, along every subsequence one can extract a further subsequence where the variance constants and the discrepancies on a countable convergence-determining family converge almost surely. Slutsky's theorem for those fixed measures gives the stated convergence in probability after standardization. Finally the centered third moment of $aG+h(Z^2-1)$ equals $8h^3$. Thus the limiting law is non-Gaussian if $h\ne0$, and normal if $h=0$. Only the limiting variable is used for this third moment; no third moment of the edge weights is assumed. This proves the theorem.

## Relation to earlier work

The original authors' 2000 follow-up [Angel–Zissimopoulos (2000)](https://doi.org/10.1016/S0166-218X(99)00138-9) gives a fixed symmetric-instance autocorrelation length $n/4$, independent of the imbalance penalty, and uses the spin expansion. That concerns correlation rather than the limiting marginal cost law.

For unweighted random graphs, Bhattacharya, Diaconis and Mukherjee [Bhattacharya–Diaconis–Mukherjee (2017)](https://doi.org/10.1214/16-AAP1205) developed limit theorems for monochromatic edge counts. We do not use their explicit Erdős–Rényi example. Bhattacharya, Das, S. Mukherjee and S. Mukherjee [Bhattacharya et al. (2022), Example 2.1, equation (2.4)](https://arxiv.org/abs/2203.02850v1) explicitly give the Gaussian plus centered chi-square limit for the dense Erdős–Rényi graph in the two-color case (v1, p.~8; v2, p.~9), which already contains the symmetric Bernoulli, $\alpha=0$ special case of the conditional law above. Their quadratic-form framework is important earlier work. The present proof treats arbitrary finite-variance weights, the ordered model, both centerings, and the entire imbalance-penalty criterion. Janson's work on uncovering a graph [Janson (2025)](https://doi.org/10.1007/s00440-025-01401-9) instead considers induced visible edges. The authors' related 1998 doctoral thesis was not available for comparison; no unconditional priority claim is made.

## AI Usage
OpenAI Dot developed the limiting-distribution proof and the conditional replica argument, investigated the original question and related literature, and prepared the mathematical exposition.

## AI Reviewers
Mathematical proof, exact source scope and literature comparison independently reviewed by a separate OpenAI Dot research agent.
