# Question and result

Remark 13.64 of Holmgren–Janson’s 2016 preprint (Holmgren and Janson 2016, 108) asks for almost-sure convergence of the typical-depth distribution and its transfer to the stopped trees $T_n$, beyond the deterministic-time results they cite from Jagers (Jagers 1975, sec. 8.5). The printed variance order $\Theta(n)$ in the remark is incompatible with logarithmic height in the standard cases. The theorem below gives the order $\log n$ and its coefficient. The shorter 2017 journal version sends the reader to the preprint for typical depth (Holmgren and Janson 2017, sec. 13, p. 125).

Use Holmgren–Janson’s assumptions (A1)–(A5). Each vertex independently bears a reproduction point process $\Xi=\sum_i\delta_{\xi_i}$ of child birth ages. Write $\mu=\mathbb E\Xi$ and $\widehat\mu(\theta)=\int e^{-\theta s}\mu(ds)$. The mean number of children exceeds one, $\mu\{0\}<1$, and $\mu$ is nonlattice. The Malthusian parameter $\alpha>0$ satisfies $\widehat\mu(\alpha)=1$, with $\widehat\mu(\theta)<\infty$ for some $\theta<\alpha$. Set $$\nu(ds)=e^{-\alpha s}\mu(ds),\qquad
 \beta=\int s\,\nu(ds),\qquad
 \sigma^2=\int(s-\beta)^2\,\nu(ds),\qquad
 X=\sum_i e^{-\alpha\xi_i}.$$ In particular $\beta,\sigma^2>0$. Let $T(t)$ contain all vertices born by time $t$, and let $D(T)$ be the depth of a uniformly sampled vertex of a fixed tree $T$.



**Theorem 1**. *Assume $\mathbb E[X\log_+ X]<\infty$, the standard Nerman nondegeneracy condition. Almost surely on survival, conditionally on the tree, $(D(T(t))-t/\beta)/\sqrt t$ converges in law and in its first two moments to $N(0,\sigma^2/\beta^3)$. For any stopping weight $\psi$ allowed by (A6$\psi$) in (Holmgren and Janson 2016), the corresponding stopped tree has the almost-sure conditional limit $$\frac{D(T_n)-(\alpha\beta)^{-1}\log n}{\sqrt{\log n}}
 \ \Longrightarrow\ N\!\left(0,\frac{\sigma^2}{\alpha\beta^3}\right),$$ again with convergence of the first two moments. In particular its conditional depth variance is asymptotic to $\frac{\sigma^2}{\alpha\beta^3}\log n$.*



# The deterministic renewal profile

Let $S_l$ be renewal sums with increments of law $\nu$, $S_0=0$. The expected discounted number of vertices of generation $l$ at time $t$ is $\mathbb E[e^{-\alpha(t-S_l)};S_l\le t]$. Let $M_t$ denote the sum over $l\ge0$, with $M_t=0$ for $t<0$. The key renewal theorem gives $M_t\to c=1/(\alpha\beta)$ and $\sup_t M_t<\infty$. For any integer $k\ge0$, the sum over $l>k$ is exactly $\mathbb E M_{t-S_{k+1}}$, by the renewal property. At $k=\lfloor t/\beta+z\sqrt t\rfloor$, the iid central limit theorem gives $$\mathbb P(S_{k+1}\le t)\ \longrightarrow\
 \mathbb P(G\ge z),\qquad G\sim N(0,\sigma^2/\beta^3).$$ The probability of $0\le t-S_{k+1}\le B$ goes to zero for every fixed $B$. Boundedness and convergence of $M$ then allow $\mathbb E M_{t-S_{k+1}}$ to be replaced asymptotically by $c\mathbb P(S_{k+1}\le t)$.

We will also use uniform moment bounds for this mean profile. For $z\ge1$, its right tail above $t/\beta+z\sqrt t$ is bounded by $C\exp[-c_1\min(z^2,z\sqrt t)]$ by the same renewal identity and a negative exponential tilt of $S_{k+1}$. For the left tail take $k=\lfloor t/\beta-z\sqrt t\rfloor\ge0$; split the sum over $l\le k$ according as $S_l<t-z$ or $S_l\ge t-z$. The first part is bounded by $e^{-\alpha z}M_{t-z}$. If $H$ is the first renewal index at time at least $t-z$, the second part is at most $C(z+1)\mathbb P(H\le k)=C(z+1)\mathbb P(S_k\ge t-z)$. Indeed after that first renewal the expected number of renewals within a window of length $z$ is $O(z+1)$, by splitting into unit intervals and restarting at the first renewal in each interval. The event is empty when $k=0$ and $t-z>0$. Otherwise $t-z-k\beta\ge\frac{\beta}{2}z\sqrt t$ for large $t$; a positive exponential tilt gives $Ce^{-c_2 z^2}$ since $k\le t/\beta$ and $z\le\sqrt t/\beta$. More explicitly both tilt estimates follow by the bound $\log\mathbb E e^{\lambda(S_1-\beta)}\le C\lambda^2$ near zero and choosing $|\lambda|$ proportional to the deviation divided by the number of summands, capped at a fixed small constant. The exponential moment on the right follows from (A5). These bounds prove uniform integrability at all fixed moment orders. In particular $$\sum_l(l-u/\beta)^2\mathbb E[e^{-\alpha(u-S_l)};S_l\le u]
 \le C(1+u),\qquad u\ge0.$$ For bounded $u$ this also follows from $\mathbb P(S_l\le u)\le e^{\lambda u}(\mathbb E e^{-\lambda S_1})^l$ for $\lambda>0$.

# The quenched profile

Let $b_v$ be the birth time of vertex $v$, and put $$B_j=\sum_{|v|=j} e^{-\alpha b_v}\delta_{b_v},
 \qquad D_j=B_{j+1}-B_j*\nu.$$ Given reproduction before generation $j$, the latter signed measure is a sum of independent, conditionally centered offspring measures with factors $e^{-\alpha b_v}$. Iterating the identity gives $B_l=\nu^{*l}+\sum_{j<l}D_j*\nu^{*(l-j-1)}$. For the three nonnegative marks $$f_t(l)=1,\qquad
 \mathbf{1}_{(l-t/\beta)/\sqrt t\le z},\qquad
 ((l-t/\beta)/\sqrt t)^2 ,$$ write $M_t(f_t)$ for the corresponding deterministic mean profile. The empirical discounted profile is $$\label{decomp}
 e^{-\alpha t}\sum_{v:b_v\le t} f_t(|v|)
 = M_t(f_t)+\sum_{j\ge0}\int K_{t,j}(s)\,D_j(ds),$$ where $K_{t,j}$ equals zero for $s>t$, and otherwise is $$\sum_{l\ge0}f_t(j+1+l)\,
    \mathbb E[e^{-\alpha(t-s-S_l)};S_l\le t-s].$$ For fixed $t$, only finitely many $j$ can contribute, since all the measures in the $j$-th term are supported after their generation-$j$ parent birth times. The identity follows first with a finite generation cutoff and then by bounded convergence against each contributing signed measure, using the bound below. Nonexplosion also follows directly by bounding the expected count of all generations born by $t$ by $e^{\lambda t}/(1-\widehat\mu(\lambda))$ for $\lambda>\alpha$.

The renewal bounds give, with $d=j+1$, $$\label{kernel}
 0\le K_{t,j}(s)\le C\left(1+\frac{(d-s/\beta)^2}{t}\right)
 \quad(0\le s\le t,\ t\ge1).$$ For fixed $j,s$, the kernel tends to $c I_f$, where $I_f$ is respectively $1,\mathbb P(G\le z),\mathbb E G^2$; the deterministic profile $M_t(f_t)$ has the same limit. This follows from the renewal result at age $t-s$, because the fixed shifts in depth and time vanish on the central limit scale.

#### Summable reproduction errors.

Choose a small $\delta>0$ and a large $L$. Call an offspring row good where its total discounted mass is at most $e^{\delta d}$ and its atoms occur by time $Ld$; discard the rest. Splitting each row and its conditional expectation this way gives $D_j=D_j^g+D_j^b$. We claim $$\begin{aligned}
 \sum_j\int \left(1+\frac{(d-s/\beta)^2}{d}\right)|D_j^b|(ds)&<\infty,
 \label{bad}\\
 \sum_j d^3 \sup_x|D_j^g((-\infty,x])|&<\infty
 \label{good}
\end{aligned}$$ almost surely.

For <a href="#bad" data-reference-type="eqref" data-reference="bad">[bad]</a>, centering costs at most twice the expected weighted positive row masses. Late births have summable expectations, by the many-to-one identity and an exponential tilt: $$\sum_{d\ge1}\mathbb E\left[\left(1+\frac{(d-S_d/\beta)^2}{d}\right)
                      \mathbf{1}_{S_d>Ld}\right]<\infty .$$ For a huge row, average over the independent parent tilted age $S_j$. With child age $x$, the expected weight is bounded by $C(1+(1+x^2)/d)$. For fixed $X$, the condition $X>e^{\delta d}$ occurs at most $C\log_+X$ times, and the sum of $1/d$ over those indices is at most $C\log(1+\log_+X)$. The constant term is therefore summable by $X\log X$. The other term is bounded by a constant times $$\mathbb E\sum_i e^{-\alpha\xi_i}(1+\xi_i^2)\log(1+\log_+X).$$ It is finite: for $u=\log(1+\log_+X)$, Young’s inequality bounds $(1+\xi^2)u$ by $C(1+\xi^3+u^3)$, where $u^3\le C\log_+X$, and (A5) gives integrability of $\sum_i e^{-\alpha\xi_i}\xi_i^3$.

For <a href="#good" data-reference-type="eqref" data-reference="good">[good]</a>, condition on parent times and set $a_v=e^{-\alpha b_v}$, $q=e^{\delta d}$. A row of mass at most $q$, divided by $q$, is the conditional law of an auxiliary mark with leftover mass at $+\infty$. Jensen bounds the squared supremum of the centered row CDF sum by $q^2$ times the squared supremum for the independent auxiliary marks with weights $a_v$. By symmetrization and the $L^2$ maximal inequality for signed partial sums, the latter expected square is at most $16\sum_v a_v^2$: conditional on the marks, order them, then take partial sums of independent signs times the weights. Ties cause no problem since threshold cuts select some of those partial sums. Countably many parents are handled by uniform finite truncation, since $\sum_v a_v<\infty$ a.s. Averaging proves that the expected squared CDF supremum is bounded by $16 e^{2\delta d}\widehat\mu(2\alpha)^j$. Choose $\delta$ so this decreases geometrically. Taking square roots and summing with $d^3$ proves <a href="#good" data-reference-type="eqref" data-reference="good">[good]</a>.

#### All-time convergence.

On $[0,Ld]$ the kernels have variation $O(d^3)$ uniformly in $t\ge1$. As functions of $u=t-s$ they are a convolution of $e^{-\alpha u}\mathbf{1}_{u\ge0}$ with a nonnegative renewal measure marked by $f_t(d+l)$. Their distributional derivative is this measure minus $\alpha$ times the kernel. A nonnegative function in this representation, bounded by $H$, has variation on an interval of length $a$ at most $C H(1+a)$, by integrating the derivative identity, with endpoint jumps bounded by $O(H)$. Here <a href="#kernel" data-reference-type="eqref" data-reference="kernel">[kernel]</a> makes $H=O(d^2)$. Stieltjes summation by parts now bounds the good integral by $O(d^3)$ times its CDF supremum, including at atoms.

For the bad integral, the height is at most $C_0t$ for all sufficiently large $t$, almost surely. Indeed the expected count of generation at least $h$ born by $t$ is at most $e^{\lambda t}\widehat\mu(\lambda)^h/(1-\widehat\mu(\lambda))$ for $\lambda>\alpha$; take integer $t$, $h=\lceil C_1t\rceil$ with $C_1$ large, then interpolate monotonically. If a parent can contribute, $d=O(t)$. Consequently <a href="#kernel" data-reference-type="eqref" data-reference="kernel">[kernel]</a> is dominated by a constant times the weight in <a href="#bad" data-reference-type="eqref" data-reference="bad">[bad]</a>. Both parts of the sum in <a href="#decomp" data-reference-type="eqref" data-reference="decomp">[decomp]</a> are thus uniformly absolutely summable for all sufficiently large real $t$.

For each fixed $j$ we may take the limit under its integral by <a href="#kernel" data-reference-type="eqref" data-reference="kernel">[kernel]</a>, <a href="#bad" data-reference-type="eqref" data-reference="bad">[bad]</a>, and the bounded support of the good part. Passing through the sum, the right side of <a href="#decomp" data-reference-type="eqref" data-reference="decomp">[decomp]</a> tends to $$c I_f\left(1+\sum_{j\ge0} D_j(\mathbb R_+)\right)
  = c I_f\lim_j B_j(\mathbb R_+).$$ The last equality is telescoping. With $f=1$ this limit is positive on survival by Nerman’s theorem (Nerman 1981; Holmgren and Janson 2016). Division by the unmarked count gives the all-time conditional weak limit (take all rational $z$) and second moment limit. Weak convergence and the bounded second moments give the first moment limit.

For the exact stopped trees $T_n=T(\tau_n)$, Nerman gives $e^{-\alpha t}Z_t^\psi\to m_\psi W>0$ on survival for every allowed weight, where $Z_t^\psi$ is the population measured with that weight. Thus $\tau_n=\log(n)/\alpha+O(1)$ almost surely; this follows by bounding $Z_t^\psi$ between two random positive multiples of $e^{\alpha t}$ from some time onward. The early-time supremum is finite by local finiteness of births and local boundedness of the characteristics. The argument does not require the weight process to be monotone or the threshold to be attained without overshoot. Apply the all-time limit at $\tau_n$ and change center and scale. This proves Theorem 1.

# Failure of natural centering without $X\log X$

Let individuals reproduce simultaneously after independent $\mathrm{Exp}(1)$ clocks, with $N\ge2$ children, independent of the clocks. Give $N$ atoms $K_i>2$ of mass $p_i=2^{-i}/(K_i-2)$ for $i\ge1$, the remaining mass at 2; choose the integers $K_i$ distinct and sufficiently large below. Its mean is $m=3$. Truncating by moving the atoms with $i>j$ to 2 gives mean $m_j=3-2^{-j}$. In this model $\alpha=m-1$, $\beta=1/m$; the natural centering coefficient is $a=m/(m-1)$ and the corresponding truncated coefficient $a_j=m_j/(m_j-1)$ satisfies $a_j-a\ge2^{-j}/4$. Both models meet (A1)–(A5) and survive surely. Use the stopping weight 1.

After fixing $K_j$, choose $n_j\ge2^j$ increasing so fast that $(a_j-a)\sqrt{\log n_j}\ge j^2$, and with probability at least $1-2^{-j}$ the truncated empirical profile at $n_j$ puts mass at least $1-2^{-j}$ within $j\sqrt{\log n_j}$ of $a_j\log n_j$. The theorem supplies that choice for each fixed truncated law; the Gaussian variances $m_j/(m_j-1)$ are uniformly bounded, so the Gaussian tails are smaller than the stated tolerance for all large $j$. Then choose $K_{j+1}$ so large that $p_{j+1}\le 2^{-j-1}\min_{i\le j}n_i^{-2}$ and $\log K_{j+1}\ge 2^{j+1}$. Start $K_1$ large enough for a positive base mass. This makes the full $X\log X$ moment infinite because the clock is independent and discount is bounded below on clocks at most 1.

Couple the final and truncated models with common clocks and offspring marks, clipping the selected tail categories to 2. Until the first difference, the next reproduction event is chosen by clocks of already born vertices, independently of its fresh offspring mark. At most $n_j$ reproduction marks are needed to reach $n_j$ vertices. The probability of disagreement is thus at most $n_j\sum_{i>j}p_i\le1/n_j$. Borel–Cantelli shows that along $n_j$, almost surely the final empirical distribution of $(D(T_{n_j})-a\log n_j)/\sqrt{\log n_j}$ has mass at least $1-2^{-j}$ above $j^2-j$, apart from finitely many $j$. This rules out the natural centering under the bare assumptions. It does not rule out a different centering.

# Related work

The mean renewal profile is the classical age-dependent branching calculation; Holmgren and Janson attribute deterministic-time normality to Jagers. The population and clock limits used here are Nerman’s. Central limit theorems for fluctuations of the total population or of fixed characteristics, for example (Iksanov, Kolesko, and Meiners 2024), concern a different random variable. The passage here is a pathwise estimate for the empirical distribution of generations and its second moment.

# AI Usage

OpenAI Dot developed the signed generation-measure expansion, the summable good and bad row bounds at $X\log X$, and the all-time renewal-kernel argument. It also constructed the finite-mean Bellman–Harris example by coupling to bounded offspring truncations at selected sizes.

# AI Reviewers

An independent OpenAI research agent checked the preprint question and print-version distinction, the conditional empirical CDF bound, the weighted $X\log X$ estimate, renewal limits and moments, bounded-variation integration, the exact stopping rule, and the finite-mean obstruction.





Holmgren, Cecilia, and Svante Janson. 2016. “Fringe Trees, Crump–Mode–Jagers Branching Processes and $m$-Ary Search Trees.” arXiv:1601.03691v1. <https://arxiv.org/pdf/1601.03691v1#page=108>.





———. 2017. “Fringe Trees, Crump–Mode–Jagers Branching Processes and $m$-Ary Search Trees.” *Probability Surveys* 14: 53–154. <https://doi.org/10.1214/16-PS272>.





Iksanov, Alexander, Konrad Kolesko, and Matthias Meiners. 2024. “Asymptotic Fluctuations in Supercritical Crump–Mode–Jagers Processes.” *The Annals of Probability*. <https://arxiv.org/abs/2109.00867>.





Jagers, Peter. 1975. *Branching Processes with Biological Applications*. Wiley.





Nerman, Olle. 1981. “On the Convergence of Supercritical General (C-M-J) Branching Processes.” *Zeitschrift für Wahrscheinlichkeitstheorie Und Verwandte Gebiete* 57: 365–95.




