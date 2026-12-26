# Original questions

Hathcock and Strogatz (2021/22) ask whether the absorption-time cumulant weights are nonnegative and increasing functions of the individual birth/death ratios at all orders, and whether off-diagonal exponential decay extends to arbitrary transition probabilities. See the [final equation (2) and Supplemental §S2B](https://arxiv.org/pdf/2103.08522v3#page=2). The [2021 version equation (5)](https://arxiv.org/pdf/2103.08522v1#page=2) states the former properties and explicitly conjectures the latter.

# Solution

Consider the finite continuous-time chain with reflecting endpoint N, absorbing 0, and starting N. Let $t_i=(b_i+d_i)^{-1}$, $r_i=b_i/d_i$, $d_i>0$, $b_i\ge0$, $r_N=0$, and define $R_{a,b}=\prod_{a\le l<b}r_l$, $h_i=\sum_{u\le i}R_{u,i}$. The source's visit matrix is $V_{ij}=(1+r_i)h_{\min(i,j)}R_{\min(i,j),i}$, and the transient Green matrix is $G=\mathrm{diag}(t_i)V$.

**Positive coefficients.** The classical endpoint passage determinant is $\mathbb E e^{-sT}=\det(I+sG)^{-1}$ (from the tridiagonal cofactor of the transient resolvent). Hence $\kappa_k=(k-1)!\mathrm{tr}(G^k)$. Expanding and grouping monomials in the independent variables $t_i$ gives
$$w^{(k)}_{\mathbf i}=(k-1)!\sum_{\sigma\in\Pi(\mathbf i)}\prod_{j=1}^k V_{\sigma_j,\sigma_{j+1}},\quad\sigma_{k+1}=\sigma_1,$$
where $\Pi$ contains distinct orderings. All factors are polynomials with nonnegative coefficients. This proves the first question.

**Sharp exponential criterion.** Each closed cycle crosses every cut between the smallest label $a$ and largest $b$ upward at least once. Its product therefore contains $R_{a,b}$; one sorted cyclic ordering contributes this product times factors at least one. Thus $w^{(k)}\ge(k-1)!R_{a,b}$. If $r_i\le\rho<1$, dropping additional upward products and using $h_i\le(1-\rho)^{-1}$ gives the matching upper bound
$$w^{(k)}\le (k-1)!\frac{k!}{\prod_j m_j!}\left(\frac{1+\rho}{1-\rho}\right)^k R_{a,b}.$$
Here $m_j$ are the multiplicities. More generally, if $R_{a,b}\le A e^{-c(b-a)}$ uniformly, $h_i$ and $1+r_i$ are uniformly bounded, and $V_{ij}\le C_0e^{-c(i-j)_+}$. The total upward displacement around a cycle is at least $b-a$. This proves exponential decay at every fixed order. Conversely $w^{(2)}_{ij}=2(1+r_i)(1+r_j)h_i^2R_{i,j}\ge2R_{i,j}$, so second-order exponential decay implies the product condition. For homogeneous interior bias the exponent is sharp. If only pointwise $r_i<1$ is assumed, the fixed sequence $r_i=i/(i+1)$ truncated with $r_N=0$ gives $w^{(2)}_{1,N}=3/N$, a counterexample to unconditional exponential decay.

**Gaussian frontier.** Under the product condition, symmetrize $G$ using detailed balance. Its symmetric representative $K$ has $K_{ij}=\sqrt{G_{ij}G_{ji}}$; zero birth rates follow by continuity. Write $K=\mathrm{diag}(\sqrt{t_i})S\mathrm{diag}(\sqrt{t_i})$, $S_{ij}=\sqrt{V_{ij}V_{ji}}$. Exponential entry bounds yield $0\le S\le CI$ uniformly and $S_{ii}\ge1$. If $a_j$ are eigenvalues of $G$, then
$$\max t_i\le\max a_j\le C\max t_i,\qquad
\sum t_i^2\le\sum a_j^2\le C^2\sum t_i^2.$$
The lower bounds follow from diagonal entries and squares; the upper bounds follow by eigenvalue min-max. The classical determinant equals the Laplace transform of $\sum_j a_j E_j$, independent unit exponentials. With $u_j=a_j/\sqrt{\sum a_j^2}$, standardized time is $\sum_j u_j(E_j-1)$. If $\max u_j\to0$, Lyapunov yields a Gaussian limit; conversely the fourth moment is bounded by 9 and the third equals $2\sum u_j^3$, so a Gaussian limit forces $\max u_j\to0$. Hence the exact Gaussian condition is $\max t_i/\sqrt{\sum t_i^2}\to0$.

# Prior and scope

The classical endpoint determinant and spectral cumulant formula, already used in the authors' 2019 work and 2022 Supplemental Eq. (S20), are not new. Their spectral normal criterion (S22) is also credited. Kent (1983) and Fill (2009), §6, already give the joint occupation-time determinant and Gaussian-square law. Our results are the coefficientwise positive formula, the exact sharp product criterion and the holding-time equivalence. The paper's own uniform subcritical regime satisfies the product condition and is not refuted.

# AI Usage and Reviewers

OpenAI Dot developed and source-checked the proof. A separate OpenAI Dot research agent independently checked both original questions, cycle expansion, decay equivalence, fixed-sequence counterexample and CLT criterion. No Lean verification or experiments are claimed.