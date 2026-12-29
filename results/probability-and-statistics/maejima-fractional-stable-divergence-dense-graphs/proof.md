# Divergence sets and dense graphs of fractional stable processes (1983)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For the fractional stable process with singular kernel considered by Maejima, the set where the positive part of its Poisson integral is infinite is almost surely a dense null $G_\delta$ set whenever the positive jump intensity is nonzero. It therefore strictly contains the set of positive jump times. The graph of every version of the process is almost surely dense in the time–value plane if and only if both jump signs have positive intensity. The proof uses the intermediate value theorem between adjacent opposite-sign poles in finite Poisson sums and controls the independent remainder at selected rational times. One-sided jump measures admit a version locally bounded on one side.

## Original questions and notation
In a 1983 paper on unbounded sample paths of a fractional stable process, Maejima [Maejima, p. 119](https://link.springer.com/content/pdf/10.1007/BF00534998.pdf#page=5) asks two questions: whether the positive part of the Poisson representation is infinite only at positive jump times, and whether the graph of every version of the process is almost surely dense in $(0,\infty)\times\mathbb R$. We give the exact answers as functions of the jump intensities, resolving both questions together.

Let $0<\alpha<1$ and $1/\alpha-1<\beta<1/\alpha$, as in [Maejima, Eq. (1.2)](https://link.springer.com/content/pdf/10.1007/BF00534998.pdf#page=1). Let $N$ be a Poisson random measure on $\mathbb R\times(\mathbb R\setminus\{0\})$ with intensity
$$
 d\nu(s,u)=ds\,(\lambda_+(s)\mathbf 1_{u>0}
 +\lambda_-(s)\mathbf 1_{u<0})|u|^{-1-\alpha}\,du,
$$
where $\lambda_+,\lambda_-\ge0$, $\lambda_++\lambda_->0$, and $\lambda_\pm(s)=\lambda_\pm$ for $s>0$. Maejima's inequality $|A_2/A_1|\le\tan(\alpha\pi/2)$ in Equation (1.1) permits the one-sided endpoints as well as both positive intensities. The construction in [Maejima, Section 2](https://link.springer.com/content/pdf/10.1007/BF00534998.pdf#page=2) uses these same constant intensities also for $s<0$. There is a sign-convention issue in the source: the literal formula $Z(t)=Z_-(-t)$ on $t<0$ in Section 1, for two independent stable processes with the same law, reverses the increasing-time jump signs there. In that convention $\lambda_+(s)=\lambda_-$ and $\lambda_-(s)=\lambda_+$ for $s<0$. We cover both conventions, including their common symmetric case. In each, $\lambda_+(s)+\lambda_-(s)=\lambda_++\lambda_-$.

For $t>0$ define the kernel and the two nonnegative extended-valued Poisson integrals
$$
 k_t(s)=|t-s|^{-\beta}-|s|^{-\beta},\qquad
 P(t)=\int [u k_t(s)]_+\,N(ds,du),\quad
 M(t)=\int [-u k_t(s)]_+\,N(ds,du),
$$
where $[x]_+=\max(x,0)$. There are almost surely no atoms with $s=0$, so no value there is needed. At $s=t>0$, set the corresponding positive or negative part of the term to $+\infty$ according to the sign of its jump, and the other to zero. Since $k_t(s)>0$ exactly when $s>t/2$ wherever the kernel is finite, $P$ and $-M$ are Maejima's $\widetilde\Delta_1$ and $\widetilde\Delta_2$ in Section 2. Their difference at fixed times represents the process $\Delta(t)$ by his Theorem 1 in that convention. In the literal Section 1 convention, the reflected negative-time stable measure gives the same integral formula with the swapped intensities. We show below that each part is finite almost surely at each fixed time.

Let
$$
 J_+=\{t>0:N(\{t\}\times(0,\infty))>0\},\qquad
 D_+=\{t>0:P(t)=+\infty\}.
$$
A version of a process means another process with the same finite-dimensional distributions. This includes, but is not limited to, modifications that agree almost surely at every fixed time.

## Main result
**Theorem 1.** If $\lambda_+>0$, then almost surely $D_+$ is a dense $G_\delta$ set of Lebesgue measure zero in $(0,\infty)$ and $J_+\subsetneq D_+$. Moreover, $D_+\setminus J_+$ is comeagre, meaning its complement is a countable union of nowhere dense sets. If $\lambda_+=0$, almost surely $D_+=J_+=\varnothing$.


**Theorem 2.** Every version of $\Delta$ has an almost surely dense graph in $(0,\infty)\times\mathbb R$ if and only if $\lambda_+\lambda_->0$. If both intensities are positive, the graph restricted to positive rational times is already almost surely dense. If $\lambda_-=0$, a real-valued jointly measurable version has a finite lower bound on every compact subinterval of $(0,\infty)$, almost surely; if $\lambda_+=0$ it has a finite upper bound instead.

## Absolute convergence and uniform bounds
The singularities of $k_1$ at $0,1$ are integrable to the power $\alpha$ since $\alpha\beta<1$. At infinity the mean value theorem gives $k_1(s)=O(|s|^{-\beta-1})$, and $\alpha(\beta+1)>1$. Hence
$$
 I=\int_{\mathbb R}|k_1(s)|^\alpha\,ds<\infty,\qquad
 \int |k_t(s)|^\alpha\,ds=t^{1-\alpha\beta}I.
$$
For a nonnegative measurable $g$ with $\int g(s)^\alpha ds<\infty$, the Poisson intensity satisfies
$$
 \int \min\{1,|u|g(s)\}\,d\nu(s,u)
 =(\lambda_++\lambda_-)
 \left(\frac1{1-\alpha}+\frac1\alpha\right)\int g(s)^\alpha\,ds.
\tag{1}
$$
Indeed, integrate separately over positive and negative marks using the substitution $v=|u|g(s)$, and note the total intensity coefficient is constant. Formula (1) shows that the Poisson sum of $|u|g(s)$ is finite almost surely: the terms larger than one have finite Poisson count, and the smaller terms have finite total expectation. In particular $P(t)$ and $M(t)$ are finite almost surely at each fixed $t$, also agreeing with Maejima's Lemma 1. Both are jointly measurable in $(t,\omega)$ as nonnegative Poisson integrals of Borel functions. A real-valued jointly measurable version is
$$
 Y(t)=
 \begin{cases}
 P(t)-M(t),&P(t),M(t)<\infty,\\
 0,&\text{otherwise}.
 \end{cases}
\tag{2}
$$
On a single probability-one event the signed sum is absolutely convergent at every positive rational time.

For $K=[a,b]\subset(0,\infty)$ set
$$
 g_K(s)=\sup_{t\in K}[-k_t(s)]_+,\qquad
 C_K=\int |u|g_K(s)\,N(ds,du).
$$
For $s\ne0$, the negative part of the kernel is continuous in $t$, including at $t=s$ where it vanishes; its supremum over $K$ is measurable. If $|s|\le2b+1$, then $g_K(s)\le|s|^{-\beta}$. For $|s|>2b+1$, the mean value theorem gives
$$
 \sup_{t\in K}|k_t(s)|\le \beta b\,2^{\beta+1}|s|^{-\beta-1}.
$$
Thus $\int g_K^\alpha<\infty$, and (1) gives $C_K<\infty$ almost surely. This holds simultaneously on a countable compact exhaustion of $(0,\infty)$. For negative $s$, $k_t(s)<0$, so the entire contribution from negative-time atoms converges absolutely and uniformly on $K$, since the terms are uniformly dominated by the summable terms defining $C_K$. It is a continuous function of $t$ there. Consequently either sign convention for Section 1 or Section 2 only changes a locally bounded continuous term; the estimates below explicitly hold for both.

## The divergence set
Almost surely the atoms of $N$ form a countable set, since its intensity is $\sigma$-finite. For each atom $(s,u)$ with $s\ne0$, the function $t\mapsto[u k_t(s)]_+$ is lower semicontinuous on $(0,\infty)$; at the pole $t=s>0$ it either tends to $+\infty$ if $u>0$, or vanishes near the pole otherwise. The sum of these nonnegative functions is lower semicontinuous, being the supremum of its finite partial sums. Hence $\{t:P(t)>m\}$ is open for every positive integer $m$.

Suppose $\lambda_+>0$. The positive-jump times in any fixed nonempty rational open interval have almost surely at least one point: the Poisson mean of the number of positive marks in $[1/n,1]$ in this interval tends to infinity. By a countable intersection, $J_+$ is dense almost surely. At each of these times the positive pole contributes $+\infty$. Thus every open set $\{P>m\}$ is dense, and
$$
 D_+=\bigcap_{m\ge1}\{P>m\}
$$
is dense $G_\delta$ by the Baire category theorem. Removing the countable set $J_+$ leaves a comeagre set, which is nonempty in every open interval. On the other hand, $P(t)<\infty$ almost surely for each fixed $t$. Joint measurability and Tonelli's theorem therefore give zero expected Lebesgue measure for $D_+\cap[a,b]$ on every compact interval. A countable exhaustion proves the null-measure claim.

If $\lambda_+=0$, all positive-time marks are negative, and the positive contribution at such a mark is $|u|[-k_t(s)]_+$. At negative-time marks the positive contribution is also bounded by $|u|[-k_t(s)]_+$, irrespective of the mark sign since $k_t(s)\le0$. Hence $P(t)\le C_K$ on every compact $K$, so $D_+$ is empty almost surely. There are no positive jumps at positive times, so $J_+=\varnothing$. This proves Theorem 1.

## One-sided jump measures
If $\lambda_-=0$, all positive-time marks are positive, and $M(t)\le C_K$ for $t\in K$, including the negative-time contribution under either convention. Formula (2) then gives $Y(t)\ge-C_K$ throughout $K$. Similarly $\lambda_+=0$ implies $Y(t)\le C_K$. Consequently a version with nondense graph exists at each one-sided endpoint. No assertion is made that every modification has those bounds at uncountably many times.

## Two-sided jump measures
Suppose $\lambda_+,\lambda_->0$. The idea is to interpolate between poles of opposite signs in a finite Poisson sum. Independent small omitted terms are then controlled at rational times chosen from the finite sum, rather than at all times simultaneously.

Let
$$
 A_n=\{(s,u):|s|\le n,\ |u|\ge1/n\},\qquad
 F_n(t)=\int_{A_n}u k_t(s)\,N(ds,du).
$$
Every $A_n$ has finite intensity. Almost surely all atom times are distinct and none is rational or zero: this follows from the diffuse time marginal on each finite Poisson restriction, and the $A_n$ exhaust the state space. Each $F_n$ is continuous between atom times, tending to $+\infty$ or $-\infty$ at every positive-time pole according to its mark sign.

Fix a rational open interval $(a,b)\subset(0,\infty)$ and a target $y\in\mathbb R$. Almost surely, for all sufficiently large $n$, there are atoms of both signs in $(a,b)$ in the finite sum. Among the finitely many ordered atom times there is then a consecutive pair with opposite signs. On the interval between them the finite function is continuous with opposite infinite limits as one approaches the two endpoints. It therefore takes the value $y$, and for each $j\ge1$ a rational time $q\in(a,b)$ satisfies $|F_n(q)-y|<1/j$.

For each positive rational $t$ denote the independent omitted sum by
$$
 \xi_n(t)=\int_{A_n^c}u k_t(s)\,N(ds,du),\qquad
 L_n(t)=\int_{A_n^c}\min(1,|u|\,|k_t(s)|)\,d\nu(s,u).
$$
Absolute convergence follows from (1). We first prove
$$
 \sup_{t\in[a,b]}L_n(t)\longrightarrow0.
\tag{3}
$$
Indeed substitute $s=tr$, $v=|u|t^{-\beta}$. The integrand becomes $\min(1,v|k_1(r)|)$; the intensity factor after summing signs is $(\lambda_++\lambda_-)t^{1-\alpha\beta}dr\,dv/v^{1+\alpha}$. For $t\in[a,b]$ the transformed remainder region is contained in
$$
 E_n=\{(r,v):|r|>n/b\text{ or }0<v<1/(na^\beta)\}.
$$
Thus
$$
 \sup_{t\in[a,b]}L_n(t)\le
 (\lambda_++\lambda_-)b^{1-\alpha\beta}
 \int_{E_n}\min(1,v|k_1(r)|)\,dr\frac{dv}{v^{1+\alpha}}
 \xrightarrow[n\to\infty]{}0
$$
by dominated convergence using the finite integral in (1). Further, $\min(1,\sum_i z_i)\le\sum_i\min(1,z_i)$ for $z_i\ge0$, so the Poisson mean formula yields
$$
 \Pr(|\xi_n(t)|>\epsilon)\le\max(1,\epsilon^{-1})L_n(t)
 \qquad(\epsilon>0).
\tag{4}
$$
Choose deterministic increasing $n_j$ so large that $j\sup_{t\in[a,b]}L_{n_j}(t)\le2^{-j}$. Enumerate the rational times in $(a,b)$, and define $T_j$ as the first rational in this enumeration where $|F_{n_j}(T_j)-y|<1/j$, or the first rational in the enumeration if no such time exists. This choice is measurable with respect to the finite configuration $N|_{A_{n_j}}$. By the crossing argument it eventually meets the approximation almost surely.

The remainder $N|_{A_{n_j}^c}$ is independent of the retained configuration. Since $T_j$ takes countably many rational values, (4) gives
$$
 \begin{split}
 \Pr(|\xi_{n_j}(T_j)|>1/j)
 &=\sum_{q\in(a,b)\cap\mathbb Q}
 \Pr(T_j=q)\Pr(|\xi_{n_j}(q)|>1/j)\\
 &\le2^{-j}.
 \end{split}
$$
By the first Borel–Cantelli lemma $|\xi_{n_j}(T_j)|\le1/j$ eventually almost surely, without independence between different $j$. On the full event of absolute convergence at every rational time,
$Y(T_j)=F_{n_j}(T_j)+\xi_{n_j}(T_j)$. Consequently $Y(T_j)\to y$ almost surely.

This holds on a single full event for all rational $y$ and rational intervals $(a,b)\subset(0,\infty)$, by countable intersection. On that event the rational-time graph of $Y$ meets every open rectangle in $(0,\infty)\times\mathbb R$. The event that a rational-time graph is dense is measurable in the countable product of rational-time coordinates. All versions have the same finite-dimensional distributions and hence the same law on this countable product, since finite cylinder events determine it. It follows that every version has almost surely dense rational-time graph. This proves Theorem 2, with no restriction on modifications at other times.

## Relation to previous work
The Poisson representation, its fixed-time convergence and the singular-spike argument for unboundedness originate in [Maejima, pp. 116–119](https://link.springer.com/content/pdf/10.1007/BF00534998.pdf#page=2); the preceding Theorem 2 there is not a graph-density theorem (its proof treats positive spikes and does not address the zero positive-intensity endpoint for upper unboundedness). Neither the general theory of fractional stable processes nor the original nowhere-boundedness result is claimed as new. Vervaat [Vervaat (1992), p. 8 (PDF 22)](https://ir.cwi.nl/pub/12930/12930D.pdf#page=22) describes Maejima's sample paths as dense in the plane with probability one, citing the exact original article but with no proof or sign qualification in that passage. The original does not prove that assertion; it explicitly poses the question. Our result supplies a proof in the two-sided case and identifies exactly the one-sided obstruction to the universal statement. Vervaat's related earlier paper [Vervaat (1985)](https://doi.org/10.1214/aop/1176993063) concerns sample path properties more generally; its full text was not recovered. Maejima's 1988 survey [Maejima (1988), Section 3.1](https://www.jstage.jst.go.jp/article/sugaku1947/40/1/40_1_19/_pdf#page=15) directs the reader to references on sample paths. The subsequent book with Embrechts [Embrechts and Maejima (2002), Chapter 6, pp. 63–66](https://www.jstor.org/stable/j.ctt7t1hk.9) discusses versions and path unboundedness, including Theorem 6.1.1, a symmetric-process unboundedness criterion from [Samorodnitsky and Taqqu, Theorem 10.2.3](https://doi.org/10.1201/9780203738818), but not graph closure in the indexed full chapter; the publisher's binary was not available. Takashima [Takashima (1989)](https://ir.library.osaka-u.ac.jp/repo/ouka/all/10817/ojm26_01_08.pdf) uses Maejima's unboundedness result in studying sample-path growth. The new conclusions concern the divergence set and the sharp sign-dependent density of the rational-time graph, rather than the earlier assertion alone.

## AI Usage
OpenAI Dot identified the original questions, derived the divergence-set and graph-density proofs, and prepared this note.
## AI Reviewers
A separate OpenAI Dot mathematical research agent independently checked the original formulation, mathematical proof and scoped priority evidence, including the negative-time sign convention and the subsequent book's discussion.
