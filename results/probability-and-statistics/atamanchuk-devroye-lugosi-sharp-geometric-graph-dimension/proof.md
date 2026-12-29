# The sharp $L^3$ threshold for a random-geometric-graph dimension estimator (2023)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract
The triangle-to-wedge dimension estimator of Atamanchuk, Devroye and Lugosi is consistent for every density in $L^3$ under their minimal radius condition $n^{3/2}r_n^d\to\infty$, $r_n\to0$. In each dimension $d\ge2$, a single fixed density belonging to every $L^p$ with $1\le p<3$ gives inconsistent dimension estimates along a subsequence at the admissible radius $r_n=n^{-4/(3d)}$. This establishes the conjectured inconsistency and the sharp universal moment threshold for the specified estimator.

Atamanchuk, Devroye and Lugosi [Atamanchuk–Devroye–Lugosi](https://arxiv.org/pdf/2311.13059v1) studied dimension estimation from an adjacency matrix when the underlying sampling density and radius are unknown. Their Theorem 1 establishes consistency under $f\in L^5$ in the sparse regime $n^{3/2}r_n^d\to\infty$, $r_n\to0$. On p. 3 of their 2023 preprint, they conjecture that their estimator fails for some densities, and ask whether $L^3$ is sufficient. The December 2024 author manuscript repeats both clauses on p. 4. We establish the exact threshold for their estimator. The more general question of whether an entirely different estimator is consistent for arbitrary densities is not addressed here.

## Theorem

Let $d$ be a positive integer and $f$ a Lebesgue probability density on $\mathbb R^d$. Independently sample $X_1,\ldots,X_n$ with density $f$. Put an edge $ij$ between two distinct sampled points if their Euclidean distance is at most $r_n>0$. Assume $r_n\to0$ and $n^{3/2}r_n^d\to\infty$.

Write $\xi_{ij}=\mathbf1_{\{|X_i-X_j|\le r_n\}}$, and define the authors' exact labeled statistics
$$
D_n=\sum_{1\le i<j<k\le n}\xi_{ki}\xi_{kj},\qquad
T_n=\sum_{1\le i<j<k\le n}\xi_{ki}\xi_{kj}\xi_{ij}.
$$
Thus one particular centered pair of edges, with center the largest label, is tested in each triple. This is the original $W_2=T_n/D_n$ (zero when $D_n=0$); it is not replaced by a statistic requiring reweighted labels, degrees or vertex locations. Let $B$ denote the closed unit ball in $\mathbb R^d$, $v_d=|B|$, and
$$
w_d=\frac{1}{v_d^2}\int_B\int_B\mathbf1_{\{|u-v|\le1\}}\,du\,dv.
$$
Use the source's estimator $\widehat d_n=\arg\min_{\ell\ge1}|W_2-w_\ell|$, with any convention if the minimum is not attained at $W_2=0$ (this event has probability tending to zero in both results). The sequence $w_\ell>0$ strictly decreases to zero (original Lemma 3); in particular $w_1=3/4$.

1. If $f\in L^3(\mathbb R^d)$, then $W_2\to w_d$ and $\widehat d_n\to d$ in probability.
2. In every $d\ge2$ there is **one fixed** probability density $f$ belonging to every $L^p(\mathbb R^d)$ for $1\le p<3$, but to no $L^3$, for which the admissible genuinely sparse radius choice $r_n=n^{-4/(3d)}$ gives a subsequence $n_j$ with $W_2\to1$ and $\mathbb P(\widehat d_{n_j}=1)\to1$.

Consequently $p=3$ is the exact universal threshold among the hypotheses $f\in L^p$ for the stated estimator and radius regime. The conclusion is not that individual densities outside $L^3$ always fail, nor that all conceivable estimators fail.

## Proof of the $L^3$ sufficient condition

Let $r=r_n$. For a cutoff $M<\infty$, put $g=f\mathbf1_{\{f\le M\}}$ and let $D_n(g),T_n(g)$ denote the same counts with each summand multiplied by $\prod_{a\in\{i,j,k\}}\mathbf1_{\{f(X_a)\le M\}}$. For $g=f$, retain every point. All expectations involving the retained points are then precisely integrals with density $g$ for each point; $g$ need not have mass one. No estimator is altered: the truncated counts are auxiliary proof variables defined from the original sample.

For $g\in L^3$, the expectations are
$$
\begin{aligned}
\frac{\mathbb E D_n(g)}{\binom n3 r^{2d}}&=
\int_B\int_B\int_{\mathbb R^d}g(x)g(x+ru)g(x+rv)\,dx\,du\,dv,\\
\frac{\mathbb E T_n(g)}{\binom n3 r^{2d}}&=
\int_B\int_B\mathbf1_{\{|u-v|\le1\}}\int_{\mathbb R^d}g(x)g(x+ru)g(x+rv)\,dx\,du\,dv .
\end{aligned}
$$
To see this, condition on the largest-label vertex $X_k=x$, integrate its two neighbors using $y=x+ru,z=x+rv$, and include the last edge for triangles. The factor $r^{2d}$ is the Jacobian. Continuity of translations in $L^3$ and Hölder's inequality yield
$$
\begin{split}
&\left|\int g(x)g(x+ru)g(x+rv)\,dx-\int g(x)^3\,dx\right|\\
&\qquad\le \|g\|_3^2\big(\|g(\cdot+ru)-g\|_3+\|g(\cdot+rv)-g\|_3\big)\longrightarrow0
\end{split}
$$
for each $u,v$. All inner integrals are at most $\|g\|_3^3$ by Hölder, so dominated convergence proves that the two normalized expectations tend to $v_d^2\int g^3$ and $v_d^2w_d\int g^3$, respectively. These are the expectation constants already obtained by the original authors.

### Concentration for bounded retained densities

Fix $M<\infty$ and choose $g=f\mathbf1_{\{f\le M\}}$. A count is a sum of indicator variables over triples. Indicators for disjoint triples depend on disjoint independent points and have covariance zero. Two triples sharing $s\in\{1,2,3\}$ vertices have a connected union of their prescribed edge graphs, with $6-s$ vertices. The event that all prescribed edges exist implies the event that the edges of a spanning tree on these vertices exist. Integrating a root with subdensity $g$ gives at most $1$. Integrating the other vertices along the spanning tree from the leaves inward gives at most $M v_d r^d$ per edge. Thus each product expectation is bounded by $(Mv_d r^d)^{5-s}$. Covariance is at most this product expectation, since the indicators have nonnegative means. There are $O(n^{6-s})$ ordered pairs of triples sharing $s$ vertices. For either count $C_n(g)$ this gives
$$
\operatorname{Var} C_n(g)\le C_{d,M}
\big(n^5r^{4d}+n^4r^{3d}+n^3r^{2d}\big).
$$
Divide by $(\binom n3 r^{2d})^2$, which is comparable to $n^6r^{4d}$ for large $n$. The terms become $O(n^{-1}+(n^2r^d)^{-1}+(n^3r^{2d})^{-1})$, all tending to zero since $n^{3/2}r^d\to\infty$. Chebyshev and the expectation calculation prove the two normalized count limits in probability for this fixed $M$.

### Removing the cutoff without fourth or fifth moments

Set $h=f-g=f\mathbf1_{\{f>M\}}$ and $K_r(x)=\mathbf1_{\{|x|\le r\}}$. Nonnegative counts satisfy
$$
0\le T_n-T_n(g)\le D_n-D_n(g).
$$
The mean difference in the wedge indicators for a fixed triple is
$$
\int f(K_r*f)^2-\int g(K_r*g)^2
=\int h(K_r*f)^2+\int g(K_r*h)(K_r*f+K_r*g).
$$
Here convolution is $(K_r*f)(x)=\int K_r(x-y)f(y)\,dy$. Young's inequality $\|K_r*u\|_3\le v_dr^d\|u\|_3$ and Hölder give
$$
\mathbb E(D_n-D_n(g))
\le 3\binom n3 (v_dr^d)^2\|h\|_3\|f\|_3^2 .
$$
This bound is uniform over $n,r$. Since $\|h\|_3\to0$ as $M\to\infty$, Markov's inequality controls the discarded contributions to each normalized count uniformly. The fixed-$M$ limits above tend to the untruncated limits by monotone convergence of $\int g^3$ to $\int f^3$. Explicitly, for tolerance $\epsilon>0$, use the triangle inequality between the original normalized count, its retained version and the two deterministic limits; take $\limsup_{n\to\infty}$ of the deviation probability and then let $M\to\infty$. It follows that
$$
\frac{D_n}{\binom n3r_n^{2d}}\xrightarrow{\mathbb P}
v_d^2\int f^3>0,\quad
\frac{T_n}{\binom n3r_n^{2d}}\xrightarrow{\mathbb P}
v_d^2w_d\int f^3 .
$$
The positivity follows because $f$ has unit mass and is nonnegative. In particular $\mathbb P(D_n=0)\to0$. The ratio tends in probability to $w_d$. For fixed $d$, strict decreasingness of $w_\ell$ guarantees a positive gap from $w_d$ to every other $w_\ell$ (the nearer of the existing adjacent terms), so the minimizing dimension equals $d$ with probability tending to one. This proves part 1.

## Proof of sharpness: a density in every smaller $L^p$

Fix $d\ge2$ and define
$$
r_n=n^{-4/(3d)},\quad n_j=2^{3j^3},\qquad
R_j=r_{n_j}=2^{-4j^3/d},\quad s_j=R_j/4,\quad
\lambda_j=2^{j^2}\qquad (j=1,2,\ldots).
$$
The radius assumptions hold: $r_n\to0$, $n^{3/2}r_n^d=n^{1/6}\to\infty$ and even $n r_n^d=n^{-1/3}\to0$. Put $c_j=(10j,0,\ldots,0)$, and let $B_j=\{x:|x-c_j|\le s_j\}$. The balls have positive volume $v_ds_j^d$, are disjoint, and the distance between any two of them is greater than 1. Thus for every $n$, since $r_n\le1$, no graph edge can join distinct balls. The series $Z=\sum_{j\ge1}\lambda_jR_j^{2d/3}=\sum_{j\ge1}2^{j^2-(8/3)j^3}$ is convergent and strictly positive. Let
$$
m_j=Z^{-1}\lambda_jR_j^{2d/3},\qquad
f(x)=\sum_{j\ge1}\frac{m_j}{v_ds_j^d}\mathbf1_{B_j}(x).
$$
This is a fixed ordinary Lebesgue density (unit total mass), not a triangular array of densities. For any $1\le p<\infty$ the disjoint supports give
$$
\int f(x)^p\,dx
=\sum_{j\ge1} m_j^p(v_ds_j^d)^{1-p}
=C_{d,p}\sum_{j\ge1}2^{p j^2-4(1-p/3)j^3},
$$
where $C_{d,p}=Z^{-p}(v_d4^{-d})^{1-p}>0$. For each $p<3$ the negative cubic term dominates; for $p=3$ the series diverges. Hence the claimed integrability is simultaneous for the very same $f$.

Consider the sample at $n=n_j$, radius $R_j$. Every ball $B_k$ for $k\ge j$ has diameter $2s_k\le R_j/2<R_j$. All sampled vertices in that ball form a clique, and any triple therein contributes equally to $T_n$ and $D_n$, regardless of labels. Let $N_j$ be the number of the $n_j$ sampled vertices in $B_j$, so $N_j$ is binomial $(n_j,m_j)$. Its mean is $n_jm_j=Z^{-1}2^{j^2+j^3/3}\to\infty$ and its variance is at most its mean. Chebyshev yields $N_j/(n_jm_j)\to1$ in probability. In particular the denominator satisfies
$$
D_{n_j}\ge\binom{N_j}{3},\qquad
\frac{\binom{N_j}{3}}{n_j^3m_j^3}\xrightarrow{\mathbb P}\frac16.
$$

Only a triple contained in some older ball $B_k$, $k<j$, can contribute to the deficit $D_{n_j}-T_{n_j}$: vertices in different balls cannot form any wedge, and every later ball is a clique. Let $D_{n_j}^{\mathrm{old}}$ be the number of wedge indicators with all three vertices in one such older ball. Given a center $x\in B_k$, the probability mass of neighbors in that ball within $R_j$ is at most $m_k (R_j/s_k)^d$, because the volume of the intersection is at most $v_dR_j^d$ and the density there is $m_k/(v_ds_k^d)$. Thus
$$
\begin{aligned}
\mathbb E D_{n_j}^{\mathrm{old}}
&\le\binom{n_j}3 \sum_{k<j} m_k^3(R_j/s_k)^{2d},\\
\frac{\mathbb E D_{n_j}^{\mathrm{old}}}{n_j^3m_j^3}
&\le4^{2d}\frac{\binom{n_j}3}{n_j^3}
\sum_{k<j}(\lambda_k/\lambda_j)^3.
\end{aligned}
$$
The sum is at most $(j-1)2^{-3(2j-1)}\to0$, since $j^2-k^2\ge2j-1$ for $k<j$. Markov's inequality now yields $D_{n_j}^{\mathrm{old}}=o_{\mathbb P}(n_j^3 m_j^3)$. The denominator bound and $0\le D_{n_j}-T_{n_j}\le D_{n_j}^{\mathrm{old}}$ imply
$$
1-W_2=\frac{D_{n_j}-T_{n_j}}{D_{n_j}}\xrightarrow{\mathbb P}0,
$$
with a vanishing probability of exceptional denominator zero. Since $w_1=3/4>w_2>w_3>\cdots>0$, whenever $W_2>w_1$ the unique closest $w_\ell$ is $w_1$. Hence $\mathbb P(\widehat d_{n_j}=1)\to1$, and every true dimension $d\ge2$ is wrongly estimated along this subsequence. The conjectured inconsistency is established and $L^3$ cannot be replaced by any one $L^p$ with $p<3$, even with all those smaller moments finite at once. $\square$

## Relation to earlier work
The expectation constants and ordinary bounded-density overlap estimates were obtained in [Atamanchuk–Devroye–Lugosi, §5](https://arxiv.org/pdf/2311.13059v1#page=12); classical geometric subgraph counts are treated in [Penrose, Ch. 3](https://doi.org/10.1093/acprof:oso/9780198506263.003.0003). The cutoff bound above removes the fourth and fifth moment requirements, and the separated-ball example proves that no smaller moment assumption suffices universally. Recent dimension testing for uniform distributions on a cube [Yuan–Yu](https://arxiv.org/abs/2510.11844) is a different statistical problem. Neither a necessity condition for each individual density nor an impossibility result for arbitrary estimators is asserted.

## AI Usage
OpenAI Dot developed the truncation argument and the fixed-density counterexample.

## AI Reviewers
A separate OpenAI Dot research agent independently checked the original question, all proof estimates, and related literature.
