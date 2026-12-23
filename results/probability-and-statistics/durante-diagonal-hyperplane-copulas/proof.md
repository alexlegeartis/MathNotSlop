# The prescribed section

A copula is the joint distribution function of random variables uniform on $[0,1]$. Let $B_1,\ldots,B_r$ partition the $n$ coordinates, $k_j=|B_j|$, and put $S_j(x)=\max_{i\in B_j} x_i$. The restriction of a copula to the arguments $x_i=s_j$ for $i\in B_j$ is the distribution function of $S=(S_1,\ldots,S_r)$.

> *The determination of high-dimensional copulas with given diagonal hyper-plane functions remains an open problem.* (Durante et al. 2016, sec. 5)

The source specifies any one block of equal coordinates and leaves the rest unrestricted (singleton blocks). It had treated the case $n=3$, $k_1=2$. This question was repeated as Open Problem 4 in (Fernández-Sánchez and Úbeda-Flores 2018). Our result allows several disjoint nonsingleton blocks.



**Theorem 1**. *A probability law $\mu$ on $[0,1]^r$, with coordinate distribution functions $\delta_j$, is the joint law of the block maxima of an $n$-copula if and only if, for every $j$, $$\delta_j(0)=0,\qquad \delta_j(t)\le t,\qquad
 0\le\delta_j(t)-\delta_j(s)\le k_j(t-s)\quad(0\le s\le t\le1).$$ There are no further constraints on the dependence between the maxima.*





*Proof.* Necessity follows because the maximum dominates each individual uniform coordinate, and a maximum in $(s,t]$ requires at least one of the $k_j$ coordinates to lie in that interval.

Draw $S\sim\mu$. Leave singleton blocks unchanged. In a block with $k\ge2$ write $F=\delta_j$ and $$G(t)=\frac{kt-F(t)}{k-1}.$$ It is a continuous distribution function with $G\ge F$. Write $A=F^{-1}$ and $B=G^{-1}$ for left quantiles. The rank $U=F(S_j)$ is uniform, $S_j=A(U)$ almost surely, and $B(U)\le A(U)$. Choose a uniformly random coordinate in this block for $A(U)$ and put $B(U)$ in every other coordinate. Each coordinate has distribution $(F+(k-1)G)/k$, the uniform distribution. The maximum remains precisely $S_j$. This construction may be performed independently over blocks conditional on $S$. ◻



For completeness, *all* lifts are described by kernels $K_s$ on the cube, measurable in $s$, supported on $\{x:S(x)=s\}$ for $\mu$-almost every $s$, satisfying $$\int K_s\{x:x_i\le t\}\,\mu(ds)=t
 \quad (i=1,\ldots,n,\ t\in\mathbb Q\cap[0,1]).$$ Integrating $K_s$ against $\mu$ then gives a lift; disintegration of any lift gives such a kernel, unique up to $\mu$-null sets. These constraints do not require conditional independence of different blocks.

# Uniqueness and singularity



**Theorem 2**. *The lift is unique if and only if every nonsingleton block has $\delta_j(t)=t$ for all $t$. In every other case there are continuum many lifts. Whenever there is a nonsingleton block, there is a singular lift.*





*Proof.* When $\delta_j$ is the identity, the block’s maximum and each coordinate are uniform. The coordinate is bounded above by the maximum, so the two are equal almost surely. If all blocks have this property the full law is forced.

Conversely, if $F\ne\mathrm{id}$ in a block, then $G>F$ somewhere. Thus $B(U)<A(U)$ with positive probability. The two quantile functions are strictly increasing on $(0,1)$, since their laws are atomless. Choose a common continuity point of strict inequality and a small interval $J$ around it such that $\sup_J B<\inf_J A$. Exchange the two halves of $J$ by a measure-preserving map $T$, fixing the complement. The alternative assignment $B(TU)$ at all nonwinning sites still lies below the maximum and still has distribution $G$. In the first lift the minimum is $B(F(S_j))$ almost surely; this identity fails on $J$ in the second. Their convex mixtures yield continuum many distinct lifts.

In the original construction all nonwinning coordinates in a nonsingleton block are measurable functions of its winning coordinate. For any location of the winner this describes a Lebesgue-null subset of the full cube, by Fubini. ◻



# Densities and entropy



**Theorem 3**. *There is an absolutely continuous lift if and only if $\mu$ is absolutely continuous and, for each $k_j\ge2$, $$\big|\{t\in[0,1]:\delta_j(t)=t\}\big|=0 .$$*





*Proof.* A full law with density has absolutely continuous block marginals. Their diagonals satisfy the stated condition by the ordinary-diagonal criterion of Jaworski (Jaworski 2009). Its maxima also have a joint density: split into the finitely many chambers with distinct designated winners, ignoring ties of Lebesgue measure zero; on each chamber $S$ is an ordinary coordinate projection.

Conversely, use the same ordinary-diagonal criterion to choose in each block a copula density $c_j$ with the prescribed maximum law; take $c_j=1$ on singletons. Write $h$ for the density of $\mu$, $d_j=\delta_j'$, and $\nu$ for the product of its marginal laws. We have $\mu\ll\nu$: the set where some $d_j(s_j)=0$ is $\mu$-null, and on its complement $\nu$ and Lebesgue measure are equivalent. With zero convention for a zero denominator, a lift has density $$c(x)=\frac{h(S(x))}{\prod_{j}d_j(S_j(x))}
         \prod_j c_j(x_{B_j}).$$ Indeed the independent product of the block laws sends $S$ to $\nu$; tilting it by $(d\mu/d\nu)(S)$ gives $S$ law $\mu$ and leaves each block marginal unchanged, since $\mathbb E_\nu[d\mu/d\nu\mid S_j]=1$. ◻



Write $e_j$ for the minimum relative entropy to the uniform cube of a single block copula having maximum law $\mu_j$ (zero for a singleton). Butucea et al. (Butucea et al. 2015) give the finiteness criterion and minimizing density in this one-block problem.



**Theorem 4**. *The infimum of the relative entropy of a lift to the full uniform cube equals $$D\!\left(\mu\,\middle\|\,\bigotimes_j\mu_j\right)+\sum_j e_j.$$ If finite, the minimizing lift is unique and is given by the preceding density formula using the entropy-minimizing block densities.*





*Proof.* For a full law $P$ with block laws $P_j$, decomposition of relative entropy gives the sum of the block relative entropies plus $D(P\|\bigotimes_jP_j)$. Under the maxima map, the latter is at least $D(\mu\|\bigotimes_j\mu_j)$ by data processing. For finite right-hand side take optimal block densities and tilt their independent product as above: equality follows because its likelihood ratio is already a function of $S$. Strict convexity gives uniqueness. If the right side is infinite no finite-entropy lift exists. ◻



# What if different sections are imposed simultaneously?

A different problem prescribes laws $\mu_\pi$ for a finite collection of different partitions $\pi$; the constraints may overlap. The single-partition conclusion of unconstrained dependence must not be used. There is nevertheless an exact compactness test. Divide $[0,1]$ into $N=2^m$ equal bins (upper endpoints included; the first also contains zero). At *every* such level require a nonnegative $N^n$ joint cell table with uniform one-coordinate sums and, for every $\pi$, aggregate cell sums equal to those of $\mu_\pi$. Here the aggregate indices are coordinatewise maxima within each block. This is a finite linear feasibility test per level. Necessity follows by rounding any true lift, since rounding commutes with maxima. Conversely draw a cell from each feasible table and jitter its coordinates independently and uniformly within their bins. The resulting laws have exact uniform margins. Their aggregate laws can be coupled to $\mu_\pi$ within $1/N$ in the sup norm since aggregate bin masses agree. A converging subsequence of the full laws exists on the compact cube; all maxima maps are continuous, so its limit is a simultaneous lift. This generic test does not provide the simple marginal criterion proved above for a fixed partition.

# Related Work

Durante et al. (Durante et al. 2016) identified the block-maximum interpretation and constructed trivariate lifts. Ordinary one-block diagonal existence and the condition for an absolutely continuous ordinary-diagonal realization predate their hyper-plane question (Jaworski 2009; Butucea et al. 2015). The ordinary-diagonal entropy optimizer is also prior (Butucea et al. 2015). The joint law of maxima is the extra prescribed information here: its dependence enters the optimal relative entropy as a separate, explicit term.

# AI Usage

OpenAI Dot developed the residual-quantile construction, the rank-swap nonuniqueness argument, and the density and entropy extensions. It compared these with the trivariate and ordinary-diagonal results.

# AI Reviewers

An independent Dot agent checked the primary question, the construction, uniqueness, absolute continuity and entropy formula. No human review or machine-checked formalization is claimed.





Butucea, Cristina, Jean-François Delmas, Anne Dutfoy, and Richard Fischer. 2015. “Maximum Entropy Copula with Given Diagonal Section.” *Journal of Multivariate Analysis* 137: 61–81. <https://doi.org/10.1016/j.jmva.2015.01.003>.





Durante, Fabrizio, Juan Fernández-Sánchez, José Juan Quesada-Molina, and Manuel Úbeda-Flores. 2016. “Diagonal Plane Sections of Trivariate Copulas.” *Information Sciences* 333: 81–87. <https://doi.org/10.1016/j.ins.2015.11.024>.





Fernández-Sánchez, Juan, and Manuel Úbeda-Flores. 2018. “Constructions of Copulas with Given Diagonal (and Opposite Diagonal) Sections and Some Generalizations.” *Dependence Modeling* 6: 139–55. <https://doi.org/10.1515/demo-2018-0009>.





Jaworski, Piotr. 2009. “On Copulas and Their Diagonals.” *Information Sciences* 179: 2863–71. <https://doi.org/10.1016/j.ins.2008.09.006>.




