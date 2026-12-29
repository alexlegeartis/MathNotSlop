# Universal Consistency of Two Empirical Moment Generating Function Normality Tests (2016–2017)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## The questions
Let $d\geq1$, and let $X_1,X_2,\ldots$ be independent identically distributed random vectors in $\mathbb R^d$, with common law $\mu$. For a sample whose affine span is all of $\mathbb R^d$, define


$$
\bar X_n=\frac1n\sum_{j=1}^nX_j,\qquad
 S_n=\frac1n\sum_{j=1}^n(X_j-\bar X_n)(X_j-\bar X_n)^{\mathsf T}.
$$


The standardized residuals $Y_{n,j}=S_n^{-1/2}(X_j-\bar X_n)$ use the positive definite symmetric inverse square root of $S_n$. Their empirical distribution $\nu_n=n^{-1}\sum_{j=1}^n\delta_{Y_{n,j}}$, where $\delta_y$ denotes unit mass at $y$, has mean zero and covariance $I_d$, the identity matrix. For $t\in\mathbb R^d$, write


$$
\begin{split}
 M_n(t)&=\int e^{t^{\mathsf T}y}\,d\nu_n(y),\\
 R_n(t)&=\int\cos(t^{\mathsf T}y)\,d\nu_n(y),\\
 M_0(t)&=e^{\|t\|^2/2},\qquad w_\gamma(t)=e^{-\gamma\|t\|^2},
 \end{split}
$$


where $\|\cdot\|$ is the Euclidean norm and $\gamma$ is a positive weight parameter. The two statistics are


$$
\begin{aligned}
 HJ_{n,\gamma}
 &=n\int_{\mathbb R^d}(M_n(t)-M_0(t))^2 w_\gamma(t)\,dt,\quad\text{(1)}\\
 HJM_{n,\gamma}
 &=n\int_{\mathbb R^d}(R_n(t)M_n(t)-1)^2 w_\gamma(t)\,dt.\quad\text{(2)}
\end{aligned}
$$


The first was introduced by Henze and Jiménez-Gamero [Henze–Jiménez-Gamero (2017/2019)](https://arxiv.org/abs/1711.07199v1) as a multivariate version of Zghoul's univariate test [Zghoul (2010)](https://doi.org/10.1080/03610918.2010.490318), whose theoretical properties were studied by Henze and Koch [Henze–Koch (2016/2020)](https://arxiv.org/abs/1612.08586v1). The second was introduced by Henze, Jiménez-Gamero and Meintanis [Henze–Jiménez-Gamero–Meintanis (2017/2019)](https://arxiv.org/abs/1706.03029v1), using their characterization of the Gaussian distribution by the product of its moment generating function and its cosine transform.

Henze and Koch, in the second open problem of [Henze–Koch (2016/2020), §6.3, p. 17 of the December 2016 preprint](https://arxiv.org/abs/1612.08586v1), conjectured almost-sure divergence of the univariate statistic for every fixed nonnormal alternative. The November 2017 multivariate preprint [Henze–Jiménez-Gamero (2017/2019), p. 9, following Theorem 4.1](https://arxiv.org/abs/1711.07199v1) raises the corresponding question beyond its assumption of an everywhere finite moment generating function. For the second statistic, the June 2017 preprint [Henze–Jiménez-Gamero–Meintanis (2017/2019), §6, p. 11, following Theorem 6.1](https://arxiv.org/abs/1706.03029v1) explicitly conjectures consistency against every alternative, including heavy-tailed laws. The survey of Ebner and Henze [Ebner–Henze (2020), §§2.2–2.3](https://arxiv.org/abs/2004.07332v1) separately restates both conjectures after Eqs. (2.20) and (2.22) of its April 2020 preprint.

The following result answers both questions, including the earlier univariate case. It strengthens the original setting of absolutely continuous sampling laws.

**Theorem 1.**
Suppose $\mu$ is non-Gaussian and is not supported on an affine hyperplane in $\mathbb R^d$. Then, almost surely,


$$
\boxed{\begin{aligned}
 \liminf_{n\to\infty}\frac{HJ_{n,\gamma}}n&>0
                    &&\text{for every }\gamma>1,\\
 \liminf_{n\to\infty}\frac{HJM_{n,\gamma}}n&>0
                    &&\text{for every }\gamma>0.
 \end{aligned}}
$$


In particular, the tests are consistent against every such alternative in the original null-limit regimes, respectively $\gamma>2$ and $\gamma>1$.


Each finite-sample integral in (1) is finite for $\gamma>1$, and the integral in (2) is finite for $\gamma>0$, by the Gaussian weight and finite support of $\nu_n$. The theorem requires neither a finite mean nor a finite covariance of $\mu$.

The proof uses the fact that $\nu_n$ always has mean zero and covariance $I_d$, irrespective of the tail behavior of the original law. Small normalized integral discrepancy implies that the standardized empirical distributions approach the standard Gaussian law. An affine convergence-of-types argument then identifies the original sampling distribution.

## Compactness of convex transforms
**Lemma 1.**
Let $U$ be an open convex subset of $\mathbb R^d$, and let $D$ be dense in $U$. Suppose $f_k:U\to[0,\infty)$ are finite convex functions such that $\sup_k f_k(t)<\infty$ for every $t\in D$. Then for every compact $K\subset U$,


$$
\sup_{k,\,t\in K} f_k(t)<\infty.
$$



*Proof.*
For each $s\in U$, choose a small simplex with $d+1$ vertices in $U$, containing $s$ in its interior. Perturb its vertices into $D$, retaining $s$ in the interior: this holds for sufficiently small perturbations by continuity of its strictly positive barycentric coordinates. Convexity bounds each $f_k$ on this new simplex by its values at the vertices, which are bounded uniformly in $k$. The interiors of the simplices so obtained form an open cover of $K$. A finite subcover gives the asserted bound.


We record two consequences for moment generating functions. Suppose probability measures $\eta_k$ converge weakly to a probability measure $\eta$ and their moment generating functions


$$
L_k(t)=\int e^{t^{\mathsf T}y}\,d\eta_k(y)
$$


have uniformly bounded values at every point of an open ball $B$ centered at zero. If $2t\in B$, then


$$
\quad\text{(3)}
 L_k(t)\longrightarrow L(t):=\int e^{t^{\mathsf T}y}\,d\eta(y).
$$


Indeed, weak convergence applies to the bounded continuous functions $\min(e^{t^{\mathsf T}y},A)$, and the error on capping at $A>0$ is bounded by $L_k(2t)/A$. Weak lower semicontinuity of the integral of a nonnegative continuous function gives the same bound on the error for $\eta$. Let $A\to\infty$ to obtain (3). If the bounds on $L_k$ hold throughout $\mathbb R^d$, the same argument gives (3) for every $t$, and $L$ is finite everywhere and continuous (dominated convergence using a small cube about each $t$).

For sufficiently small $\delta>0$, the points $\delta\varepsilon$, $\varepsilon\in\{-1,1\}^d$, all belong to $B$. Hence


$$
\quad\text{(4)}
 \int e^{\delta\sum_{i=1}^d|y_i|}\,d\eta_k(y)
 \leq\sum_{\varepsilon\in\{-1,1\}^d}L_k(\delta\varepsilon).
$$


The right-hand side is bounded uniformly in $k$, and the corresponding bound for $\eta$ follows from weak lower semicontinuity. In particular all polynomial moments of fixed degree converge under weak convergence with these bounds. Also the cosine transform of $\eta$,


$$
Q(t)=\int\cos(t^{\mathsf T}y)\,d\eta(y),
$$


is real analytic on $\mathbb R^d$: at each real $t$, the power series of $\cos(t^{\mathsf T}y+h^{\mathsf T}y)$ in $h$ can be integrated term by term for $|h_i|<\delta$, because the sum of absolute values of its terms is bounded by $e^{\delta\sum_i|y_i|}$. The exponential integrability just proved is sufficient for this local argument at every real $t$.

## The first discrepancy
**Lemma 2.**
Let $\eta_k$ be finitely supported probability measures on $\mathbb R^d$ with mean zero and covariance $I_d$, and let $L_k$ denote their moment generating functions. If


$$
\int_{\mathbb R^d}(L_k(t)-M_0(t))^2w_\gamma(t)\,dt
 \longrightarrow0
$$


for some $\gamma>1$, then $\eta_k$ converges weakly to $N_d(0,I_d)$.

*Proof.*
The second moments satisfy $\int\|y\|^2\,d\eta_k(y)=d$, so the sequence is tight. Consider any weakly convergent subsequence with limit $\eta$. Refine it so that the discrepancies tend to zero almost everywhere (choose squared integral norms summable along a further subsequence). The Gaussian weight is strictly positive, so this gives a set $D$ of full Lebesgue measure, dense in $\mathbb R^d$, on which $L_k(t)\to M_0(t)$. In particular $\sup_k L_k(t)<\infty$ for each $t\in D$.

The functions $L_k$ are convex. Lemma 1 gives local uniform bounds throughout $\mathbb R^d$. By (3), the limiting moment generating function $L$ is finite and $L_k(t)\to L(t)$ for every $t$. Hence $L=M_0$ on $D$, and therefore everywhere by continuity. The uniqueness theorem for moment generating functions, applied to each one-dimensional projection, and the Cramér–Wold theorem identify $\eta=N_d(0,I_d)$. Every weak subsequential limit of the original tight sequence is the same Gaussian, proving convergence.


## The product discrepancy
**Lemma 3.**
Let $\eta_k,L_k$ be as in Lemma 2, and write


$$
Q_k(t)=\int\cos(t^{\mathsf T}y)\,d\eta_k(y).
$$


If


$$
\int_{\mathbb R^d}(Q_k(t)L_k(t)-1)^2w_\gamma(t)\,dt
 \longrightarrow0
$$


for some $\gamma>0$, then $\eta_k$ converges weakly to $N_d(0,I_d)$.

*Proof.*
As before, choose any weak subsequential limit $\eta$ and refine the corresponding subsequence so that $Q_k(t)L_k(t)\to1$ on a set $D$ of full Lebesgue measure. For each fixed $t$, weak convergence also gives $Q_k(t)\to Q(t)$, the cosine transform of $\eta$.

First we bound the moment generating functions near zero. As $\cos u\geq1-u^2/2$, the exact covariance and mean of $\eta_k$ give


$$
Q_k(t)\geq1-\tfrac12\int(t^{\mathsf T}y)^2\,d\eta_k(y)
          =1-\tfrac12\|t\|^2.
$$


In particular $Q_k(t)\geq1/2$ on the open unit ball $B_1$. On the dense set $D\cap B_1$, convergence of the product then implies $\sup_k L_k(t)<\infty$. Lemma 1 gives uniform bounds on compact subsets of $B_1$. By (4), the limit $\eta$ has exponential moments near the origin, the first two moments of $\eta_k$ converge to those of $\eta$, and $Q$ is real analytic throughout $\mathbb R^d$. Thus $\eta$ has mean zero and covariance $I_d$.

We next use this local information to obtain global bounds. Since $Q(0)=1$, the identity principle for real-analytic functions implies that the zero set of $Q$ has empty interior. The set $O=\{t:Q(t)\ne0\}$ is therefore open and dense in $\mathbb R^d$. The set $D\cap O$ is dense as well. At each $t\in D\cap O$, we have $Q_k(t)\to Q(t)\ne0$ and $Q_k(t)L_k(t)\to1$, so $L_k(t)\to1/Q(t)$. In particular $\sup_k L_k(t)<\infty$; the finitely many earlier terms are finite even if the corresponding $Q_k(t)$ vanish.

Apply Lemma 1 again, now on the whole space, to obtain uniform bounds on $L_k$ on every compact subset of $\mathbb R^d$. Equation (3) gives an everywhere finite limiting moment generating function $L$ and $L_k(t)\to L(t)$ for every $t$. Passing to the limit in the product on $D$ and then using continuity gives


$$
Q(t)L(t)=1,\qquad t\in\mathbb R^d.
$$


The exact Gaussian characterization in [Henze–Jiménez-Gamero–Meintanis (2017/2019), Corollary 2.2 of the June 2017 preprint, p. 4](https://arxiv.org/abs/1706.03029v1) now applies: a centered nondegenerate law with everywhere finite moment generating function and this product identity is Gaussian. This characterization follows from evenness of $Q$, the resulting symmetry of the law (by uniqueness of the moment generating function), and Volkmer's univariate characteristic-function product characterization [Volkmer (2014)](https://doi.org/10.2991/jsta.2014.13.1.7) on each projection. The latter uses the earlier cumulant characterization of Fryntov [Fryntov (1988)](https://doi.org/10.1137/1133097). Since $\eta$ has covariance $I_d$, it follows that $\eta=N_d(0,I_d)$. All weak subsequential limits are identical, so the lemma follows.


## Affine convergence of types
**Lemma 4.**
Suppose probability measures $\rho_k$ converge weakly to $\rho$ on $\mathbb R^d$, and their images under the affine maps $x\mapsto A_kx+b_k$ converge weakly to $\eta$, where $A_k$ are real $d\times d$ matrices and $b_k\in\mathbb R^d$. If neither $\rho$ nor $\eta$ is supported on an affine hyperplane, then some subsequence of $A_k,b_k$ converges to $A,b$, where $A$ is invertible and $\eta$ is the image of $\rho$ under $x\mapsto Ax+b$.

*Proof.*
Choose affinely independent support points $x_0,\ldots,x_d$ of $\rho$ and sufficiently small open balls $U_i$ about them. For all choices $z_i\in U_i$, the matrix with columns $z_i-z_0$, $1\leq i\leq d$, is invertible with uniformly bounded inverse norm. By weak convergence, there is a fixed $\epsilon>0$ with $\rho_k(U_i)>\epsilon$ for all sufficiently large $k$ and all $i$. Tightness of the image laws provides $R>0$ such that their mass outside the radius-$R$ closed ball is less than $\epsilon$. Therefore for each $i$ there is $z_{k,i}\in U_i$ with $\|A_k z_{k,i}+b_k\|\leq R$.

The matrix with columns $A_k(z_{k,i}-z_{k,0})$ has columns of norm at most $2R$. Multiplying by the inverse of the matrix with columns $z_{k,i}-z_{k,0}$ shows that $A_k$ is bounded. The bound at $z_{k,0}$ then shows that $b_k$ is bounded. Take a subsequence $A_k\to A$, $b_k\to b$. For every bounded continuous function $h$, the functions $h(A_kx+b_k)$ converge uniformly on compact sets to $h(Ax+b)$. Tightness of $\rho_k$, followed by weak convergence, thus gives convergence of their integrals. Hence $\eta$ is the image of $\rho$ under $x\mapsto Ax+b$. The matrix $A$ is invertible, since otherwise $\eta$ would be supported on a proper affine subspace.


## Proof of Theorem 1
The raw empirical laws $\mu_n=n^{-1}\sum_{j=1}^n\delta_{X_j}$ converge weakly to $\mu$ almost surely. Also, the sample eventually has full affine span almost surely: choose small positive-probability neighborhoods of $d+1$ affinely independent support points, as in Lemma 4. An infinite independent sample almost surely visits each, and the points selected from these neighborhoods span $\mathbb R^d$ affinely. Henceforth work on the probability-one event on which both properties hold.

For any $\gamma$ in the respective finite-integral range, suppose that one of the normalized statistics in Theorem 1 has zero lower limit. Choose a subsequence $n_k$ along which this ratio tends to zero. Lemma 2 or Lemma 3 gives $\nu_{n_k}\Rightarrow N_d(0,I_d)$. But $\nu_{n_k}$ is the image of $\mu_{n_k}$ under the affine map


$$
x\longmapsto S_{n_k}^{-1/2}x-S_{n_k}^{-1/2}\bar X_{n_k}.
$$


By Lemma 4, the standard Gaussian is an invertible affine image of $\mu$. This forces $\mu$ to be Gaussian, contrary to the hypothesis. Thus neither normalized statistic can have zero lower limit, and nonnegativity proves the claimed strictly positive lower limits. The deterministic argument holds for every admissible $\gamma$ on the same initial probability-one event.

For the first test with $\gamma>2$ and the second with $\gamma>1$, the original null weak-limit theorems make the null distributions of the statistics tight. Consequently for every fixed positive nominal significance level their upper critical quantiles remain bounded, whereas under every stated alternative both test statistics diverge almost surely. This proves universal consistency in those regimes without needing a new null calibration.

## Relation to earlier work
The test definitions, null asymptotic laws, relevant Gaussian characterizations and consistency lower bounds under the everywhere-finite-moment-generating-function assumption are due to the respective original authors [Zghoul (2010)](https://doi.org/10.1080/03610918.2010.490318), [Henze–Koch (2016/2020)](https://arxiv.org/abs/1612.08586v1), [Henze–Jiménez-Gamero (2017/2019)](https://arxiv.org/abs/1711.07199v1), [Henze–Jiménez-Gamero–Meintanis (2017/2019)](https://arxiv.org/abs/1706.03029v1). Universal consistency of other tests using empirical characteristic functions was established much earlier, for example by Csörgő [Csörgő (1989)](https://doi.org/10.1007/BF02614082). Weak convergence, convexity and affine convergence of types are classical. The additional step here is to derive sufficient exponential moment control from the empirical discrepancies for these two particular tests. For the product statistic, the analyticity of the limiting cosine transform permits propagation of the moment bounds globally before applying the existing characterization.

The survey of Chen and Genton [Chen–Genton (2022/2023), Table 1, p. 122](https://marcgenton.github.io/2023.CG.ISR.pdf#page=9), published online in 2022, already labels both tests universally consistent and cites the original papers. Its §4.2 gives the respective formulas and null theory but not a proof of consistency for arbitrary alternatives. Madukaife et al. [Madukaife et al. (2023/2024), §4, p. 38](https://doi.org/10.22034/jirss.2024.713812) likewise call the first test universally consistent while citing the original paper; their contribution concerns a different principal-component statistic. Thus universal consistency is not first asserted here. We provide proofs of the conjectured properties beyond the original moment hypotheses. The two original questions are treated jointly; the earlier univariate case and the later survey formulations are not additional results. We do not address the separate signed-integral variant of the product test, tests for GARCH models, the other open problem in [Henze–Koch (2016/2020), §6.3](https://arxiv.org/abs/1612.08586v1), or extension of the null asymptotic theory to smaller weight parameters.

## AI Usage
OpenAI Dot developed the proofs, searched the related literature and prepared this note.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed both exact original questions, the joint mathematical proof and the available related literature. No human or Lean review is claimed.
