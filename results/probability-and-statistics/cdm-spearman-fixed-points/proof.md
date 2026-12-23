# Original question and theorem

In §11.1(3), Chatterjee, Diaconis and Meckes (Chatterjee, Diaconis, and Meckes 2005) specify Mallows weights proportional to $\theta^{d(\sigma,\sigma_0)}$, with fixed $0<\theta<1$, and name the sum of squared rank differences as a choice of $d$. They conjecture a Poisson law for the number of fixed points *under very mild conditions*. We analyze their named metric at identity center: $$\Pr(\pi_n=\pi)=Z_n^{-1}\theta^{C(\pi)},\qquad
 C(\pi)=\sum_{i=1}^{n}(i-\pi(i))^2,\qquad
 F_n=\#\{i:\pi_n(i)=i\}.$$ The counterexamples concern this fixed-tilt case, not all interpretations of the unspecified conditions.



**Theorem 1**. *For every $0<\theta<1$ there are positive real-analytic functions $\alpha=\alpha(\theta)$ and $v=v(\theta)$, given by block sums below, such that $F_n$ has mean $\alpha n+O(1)$, variance $vn+O(1)$, and a Gaussian local limit on scale $\sqrt n$. Moreover $$\lim_{n\to\infty}\inf_{\lambda\ge0}
 d_{\mathrm{TV}}\big(\mathcal L(F_n),\operatorname{Pois}(\lambda)\big)
 =d_{\mathrm{TV}}\big(N(0,v),N(0,\alpha)\big).$$ For $v\ne\alpha$, put $a=\min(v,\alpha)$, $b=\max(v,\alpha)$, and $x^2=ab\log(b/a)/(b-a)$. The right side equals $2[\Phi(x/\sqrt a)-\Phi(x/\sqrt b)]$, with $\Phi$ the standard normal cdf. It vanishes if and only if $v=\alpha$. That equality set is locally finite in $(0,1)$ and is disjoint from $(0,1/100]$.*



# Exponential weight bound for indecomposable blocks

A cut $k$ is preserved if $\pi([k])=[k]$. A permutation is indecomposable if it preserves no interior cut. Let $a_n$ be the total weight of the indecomposable permutations of $[n]$. We prove $$
 a_n/Z_n\le C_\theta e^{-c_\theta n},$$ with constants uniform on compact subintervals of $(0,1)$.

Fix a large integer $R$. Take interior cuts spaced $4R$ apart, each with a box $[k-R+1,k+R]\subset[1,n]$; their number $m$ is at least $n/(5R)$ for sufficiently large $n$. Call a cut clean if every arc crossing it has length at most $R$, so both endpoints of each crossing arc lie in its box. A long arc of length $\ell>R$ meets at most $1+\ell/(4R)\le 2\ell/R$ grid cuts. If at least $m/2$ cuts are not clean, the sum of the long lengths is at least $mR/4\ge n/20$, and the energy is at least $Rn/20$. Split $\theta^{C}$ into two equal factors and bound the sum of the second factor by independent row choices. The exceptional weight divided by $Z_n\ge1$ is at most $$\left(\theta^{R/40}
            \sum_{d\in\mathbb Z}\theta^{d^2/2}\right)^n .$$ Choose $R$ so the bracket is below one.

At a clean cut, there are equally many arcs in each direction. Pair their sources in increasing order and swap their images. With old arcs $x\to y,u\to z$, where $x,z\le k<u,y$, the energy decreases by $2(u-x)(y-z)>0$. This removes every crossing without affecting any other grid cut, since the operation is confined to the box. The one-cut energy comparison is the same convex uncrossing used by Biskup and Richthammer (Biskup and Richthammer 2015, secs. 4,6); we use it simultaneously on disjoint boxes.

For an indecomposable input, apply this operation to any subset $S$ of the clean cuts. The output preserves exactly $S$ among the grid cuts. Thus the output identifies $S$ and has at most $B^{|S|}$ preimages, where $B=(2R)!$: in each altered box the set of images of its positions is unchanged. Charge a pair (input, $S$) its input weight times $B^{-|S|}$. Every output receives at most its own weight, since the operation only decreases energy. A nonexceptional indecomposable input has at least $m/2$ clean cuts and contributes its weight times at least $(1+B^{-1})^{m/2}$ when summed over $S$. This gives the exponential bound after adding the exceptional weight. A compact range of tilts admits one sufficiently large $R$ and a common strict bound on the bracket.

# The block law and Gaussian parameters

Write $D(\pi)=n-F(\pi)$ for the defect of a permutation of $[n]$. Decomposition at all preserved cuts gives a sequence of indecomposable blocks, with additive energy and defect. Define $$A(z,s)=\sum_{k\ge1} z^k
     \sum_{\pi\text{ indecomposable on }[k]}
           \theta^{C(\pi)}e^{sD(\pi)} .$$ If $Z_n(s)$ is the total weight tilted by $e^{sD}$, then $\sum_n Z_n(s)z^n=(1-A(z,s))^{-1}$. In particular $Z_n(0)=Z_n$.

Concatenation gives $Z_{n+m}\ge Z_nZ_m$ and independent row choices give an exponential upper bound. Thus $\Lambda=\lim Z_n^{1/n}$ exists and $Z_n\le\Lambda^n$. Put $r=\Lambda^{-1}$. By the exponential bound the series for $A$ converges on a disk larger than $|z|\le r$ for all sufficiently small complex $s$, since $D\le k$. For real $0\le z<r$, nonnegative summation gives $A(z,0)<1$. If $A(r,0)<1$, the reciprocal would be analytic on a larger disk, contradicting the radius of $\sum Z_nz^n$. Hence $A(r,0)=1$. This defines a probability law on indecomposable blocks, with mass $r^k\theta^{C(\pi)}$ for a block $\pi$ of length $k$. Write $K,D$ for its length and defect. The parameters are $$
 \mu=\frac{\mathbb E D}{\mathbb E K},\qquad
 \alpha=1-\mu,\qquad v=\frac{\mathbb E(D-\mu K)^2}{\mathbb E K}.$$ Both $\alpha$ and $v$ are positive: the singleton has one fixed point, and it and the two-point transposition have different defect fractions and positive weights.

The zero $r$ of $1-A(z,0)$ is simple. It is the only zero on $|z|\le r$, since equality in the triangle inequality would force the singleton monomial $z$ to be positive. A slightly larger disk contains no additional zero, and for small complex $s$ it contains just the analytic root $r(s)$. Subtracting the pole and applying Cauchy’s coefficient bound on its boundary gives uniformly near $s=0$, $$
 Z_n(s)=c(s)r(s)^{-n}+O((r+\delta)^{-n}),\qquad
 c(s)=\frac{1}{r(s)A_z(r(s),s)}$$ for some $\delta>0$. The first two derivatives at zero of $\log(r/r(s))$ are $\mu$ and $v$, by differentiating $A(r(s),s)=1$ under the block law. Since $Z_n(s)/Z_n(0)$ is the defect moment generating function, the simple-pole expansion gives the mean, variance and centered ordinary CLT.

The sums have certified tails. In fact $Z_{n+m}\le C_0 Z_nZ_m$, with $C_0=\exp((1+\theta^2)/(1-\theta^2))$. Split at the single cut $n$ by the same sorted-source swap. For a fixed output, the source sets determine the input, and each paired $x\le n<u$ charges a weight penalty at most $\theta^{2(u-x)}$. Dropping the equality constraint on the two set sizes bounds their summed weights by $$\prod_{j\ge1}(1+\theta^{2j})
 \prod_{j\ge0}(1+\theta^{2j})\le C_0 .$$ Hence $Z_n^{1/n}\le\Lambda\le(C_0 Z_n)^{1/n}$. These bounds and the exponential bound permit finite-accuracy truncation of the block sums.

Finally $\log\Lambda$ is finite and convex as a function of $\log\theta$, being the pointwise limit of $n^{-1}\log Z_n$ in that variable. Its continuity and the compact-uniform bound the exponential bound give convergence of $A$ on a common larger disk for complex tilts near any fixed real $\theta$, by domination with their absolute values. The implicit root and the quantities in the moment formulas are consequently locally analytic.

# Local limit and best Poisson error

For $t$ bounded away from $0$ in $[-\pi,\pi]$, $1-A(z,it)$ is nonzero on $|z|\le r$. Equality in the triangle inequality would again force $z=r$, and the two-point transposition and the three-cycle would respectively force $e^{2it}=e^{3it}=1$. Compactness gives a uniform larger zero-free disk for these $t$, and Cauchy’s bound makes the characteristic function there exponentially small in $n$. Near zero, the simple-pole expansion and $$\log(r/r(it))=i\mu t-vt^2/2+O(|t|^3)$$ give an integrable Gaussian bound after scaling $t=u/\sqrt n$. Fourier inversion and dominated convergence in this scaled integral give $$\sup_{j\in\mathbb Z}
 \left|\sqrt n\,\Pr(F_n=j)
       -\varphi_v\!\left(\frac{j-\alpha n}{\sqrt n}\right)\right|
 \longrightarrow0,$$ where $\varphi_v$ is the $N(0,v)$ density. Uniformity holds since the remaining oscillatory factor has absolute value one. On any $O(\sqrt n)$ central window sum this local error, then let its normalized width grow using the ordinary CLT. This proves an $\ell^1$ approximation by the discretized Gaussian.

If $\lambda_n/n\not\to\alpha$, or if $|\lambda_n-\alpha n|/\sqrt n\to\infty$ while $\lambda_n/n\to\alpha$, concentration gives a subsequence on which the total variation distance tends to one. On every subsequence on which $(\lambda_n-\alpha n)/\sqrt n\to b$ is finite, Stirling’s local approximation and tail tightness give the corresponding discretization of $N(b,\alpha)$. The limiting distance is therefore the distance from $N(0,v)$ to $N(b,\alpha)$. For two centered decreasing symmetric densities, shifting one cannot increase their overlap integral: at each level, the intersection of their superlevel intervals is largest when their centers coincide. Thus $b=0$ minimizes the distance, achieved asymptotically by $\lambda_n=\alpha n$. The two centered densities cross at the stated $\pm x$, proving the formula.

At small $\theta$, an indecomposable block of length $k$ has energy at least $2(k-1)$ by counting its crossed cuts. Splitting the weight as before gives $a_k\le\theta^{k-1}Q^k$ for $k\ge2$, where $Q=\sum_d\theta^{d^2/2}\le11/9$ if $\theta\le1/100$. The series of upper bounds for $k^2a_k$ starts at most $121/2025$ and has ratio at most $11/400$. Consequently $U=\sum_{k\ge2}k^2a_k<1/10$ in this range. The block law gives $\mu\le U$, hence $\alpha>9/10$. The numerator in $v$ is at most $U$ from nonsingletons and at most $\mu^2$ from singletons. Thus $v<11/100$. The analytic difference $v-\alpha$ is not identically zero, so its zeros in $(0,1)$ are isolated.

# Related Work

Biskup and Richthammer (Biskup and Richthammer 2015) study the infinite-volume quadratic spatial-permutation model, using crossing-image swaps and sparse pre-cuts in their Gibbs analysis. The disjoint finite-window surgery and weighted counting argument here give the exponential block bound needed for the local limit. Zhong (Zhong 2023) studies increasing subsequences for Spearman-type models; the fixed-parameter cycle limit for inversion-based Mallows permutations (He, Müller, and Verstraaten 2023) has a different energy.

# AI Usage

OpenAI Dot developed the disjoint-cut weight comparison, the resulting analytic block formulas, and the conversion of the local limit into an optimal Poisson distance.

# AI Reviewers

A separate OpenAI review checked the exact primary wording, the cut surgery and preimage weight bounds, block normalization and analyticity, the Fourier local limit and the optimal Gaussian overlap, including the explicit low-temperature separation.





Biskup, Marek, and Thomas Richthammer. 2015. “Gibbs Measures on Permutations over One-Dimensional Discrete Point Sets.” *The Annals of Applied Probability* 25 (2): 898–929. <https://doi.org/10.1214/14-AAP1013>.





Chatterjee, Sourav, Persi Diaconis, and Elizabeth Meckes. 2005. “Exchangeable Pairs and Poisson Approximation.” *Probability Surveys* 2: 64–106. <https://doi.org/10.1214/154957805100000096>.





He, Jimmy, Tobias Müller, and Teun Verstraaten. 2023. “Cycles in Mallows Random Permutations.” *Random Structures & Algorithms*. <https://doi.org/10.1002/rsa.21169>.





Zhong, Chenyang. 2023. “The Length of the Longest Increasing Subsequence of Mallows Permutation Models with $L^1$ and $L^2$ Distances.” arXiv:2303.09688. <https://arxiv.org/abs/2303.09688>.




