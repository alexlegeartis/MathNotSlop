# Original question

Let $X_i$ be independent identically distributed increments with bounded continuous density $f$, $f(0)>0$, mean zero and variance $\sigma^2\in(0,\infty)$. From zero put $S_j=\sum_{i\le j}X_i$, $A_j=\sum_{i\le j}S_i$. These are the hypotheses and integrated walk of Caravenna and Deuschel (Caravenna and Deuschel 2008). The conjecture in their March 2007 preprint (Caravenna and Deuschel 2007, sec. 1.5, Eq. (1.21)), renumbered (1.22) on p. 2396 of (Caravenna and Deuschel 2008), asks for the following comparison.

> $$\mathbb P(A_1,\ldots,A_N\ge0\mid A_{N+1}=A_{N+2}=0)
>  \asymp N^{-1/2}.$$ *F. Caravenna and J.-D. Deuschel, 2007 preprint Eq. (1.21) (Caravenna and Deuschel 2007); 2008 journal Eq. (1.22) (Caravenna and Deuschel 2008).*



**Theorem 1**. *There are positive constants $c,C$, depending on the increment law, such that for every $N\ge1$, $$cN^{-1/2}\ \le\
 \mathbb P(A_1,\ldots,A_N\ge0\mid A_{N+1}=A_{N+2}=0)\
 \le\ CN^{-1/2}.$$ Conditioning is by the bridge density as in (Caravenna and Deuschel 2008, sec. 2.2).*



# Pointwise bridges and reversal

Write $W_j=(S_j,A_j)$ and allow $W_0=(s,a)$. A post-integrated step with increment $x$ sends $(s,a)$ to $(s+x,a+s+x)$. Set $R(s,a)=(-s,a)$. Conjugating the inverse step by $R$ gives $(s,a)\mapsto(s+x,a+s)$, the pre-integrated walk with the *same* increment law. Its area from zero at time $j$ is the post-integrated area at $j-1$.

Write $p_\ell(u,v)$ for the free post-integrated transition density, and $p_\ell^+(u,v)$ for the subdensity restricted to nonnegative area at steps $1,\ldots,\ell$. At a fixed terminal state, integrate over all but two adjacent increments and solve for these two. Their columns in the terminal map are $(1,\ell-j+1)$ and $(1,\ell-j)$, so the absolute determinant is one. The result is independent of the chosen adjacent pair: the two full affine coordinate changes (free increments and terminal state) both have determinant of absolute value one. This defines the original pointwise density, equivalently integrating in area coordinates with the final two areas fixed. For the free density, continuity also follows by bounded convergence using $f$. Reversing the path and reflecting velocity converts a post-bridge into a pre-bridge with its starting and ending states reflected and exchanged. The product of increment densities is unchanged under this reversal.

We use the uniform local limit theorem of (Caravenna and Deuschel 2008, Proposition 2.3). In coordinates $$T_\ell(s,a)=\big(s/(\sigma\sqrt\ell),a/(\sigma\ell^{3/2})\big)$$ the free density from zero, multiplied by $\sigma^2\ell^2$, converges uniformly to the strictly positive Gaussian density of $(B_1,\int_0^1B_t\,dt)$. From $u=(s,a)$ the unscaled deterministic shift is $(s,a+\ell s)$. In particular $\sup_{u,v}p_\ell(u,v)\le C\ell^{-2}$, and $p_\ell(u,v)\ge c_K\ell^{-2}$ when both scaled endpoints belong to a fixed compact set $K$. The pre-walk has the same upper bound by the area shear $A_\ell\mapsto A_\ell-S_\ell+S_0$, whose determinant is one.

# Two surviving outer blocks

Let $\Omega_m$ denote post-integrated survival from zero through time $m$. Its probability is of order $m^{-1/4}$ by (Dembo, Ding, and Gao 2013, Theorem 1.1, Eq. (8)). The pre-walk survival probability is $\mathbb P(\Omega_{m-1})$. For either walk, survival and the event $A_m\ge a_0m^{3/2}$ for fixed $a_0>0$ are increasing in the independent increments. The product association inequality and the area central limit theorem therefore give an intersection probability at least $c_0m^{-1/4}$ for large $m$.

To impose an upper cutoff without losing this order, for either walk we have $$\label{cap}
 \mathbb P\big(\text{survival through }m,\ \max_{j\le m}|S_j|>D\sqrt m\big)
 \le C D^{-2}m^{-1/4}.$$ Partition the times in blocks $(u_j,v_j]$, where $v_j=\lfloor m2^{-j}\rfloor>0$, $u_j=\lfloor m2^{-(j+1)}\rfloor$. Choose $b_j=c_*2^{-j/8}$ summing to one. If the total maximum exceeds $D\sqrt m$, in some block its own increment maximum exceeds $Db_j\sqrt m$. This block event is independent of survival to $u_j$. Survival to $u_j$ has probability at most $C m^{-1/4}2^{j/4}$, since $u_j+1>m2^{-(j+1)}$. The block event has probability at most $CD^{-2}2^{-3j/4}$ by the square-integrable martingale maximal inequality and $v_j-u_j\le m2^{-j}$. Sum the products to obtain <a href="#cap" data-reference-type="eqref" data-reference="cap">[cap]</a>. On the complementary cutoff event, the area is at most $Dm^{3/2}$. Fix $D$ sufficiently large. It follows that for each of the two walks, the surviving measure of $$B_m=\{(s,a): |s|\le D\sqrt m,\quad a_0m^{3/2}\le a\le Dm^{3/2}\}$$ is at least $c m^{-1/4}$. This box is invariant under $R$.

# Interior bridges

We claim that for every compact $K\subset\mathbb R\times(0,\infty)$ and all sufficiently large $\ell$, $$\label{middle}
 p_\ell^+(u,v)\ge c_K\ell^{-2}
 \qquad(T_\ell u,T_\ell v\in K).$$ Consider a sequence with $T_\ell u\to u_*$, $T_\ell v\to v_*$. For the first $j=\lfloor t\ell\rfloor$ steps, with fixed $0<t<1$, the density of the free bridge relative to the free walk is $$p_{\ell-j}(W_j,v)/p_\ell(u,v).$$ The ratio is bounded by the local limit theorem; on compact sets of intermediate scaled states it converges uniformly to the analogous Kolmogorov transition-density ratio. Donsker’s principle for the increments, followed by integration, gives convergence of the free velocity and area. This and the bounded ratio identify convergence of the bridge on each initial proper subinterval. For tightness at the other end, reverse and reflect and apply the same bound to the pre-bridge. The pre-walk has the same free functional limit, since its area difference is $S_0-S_j$. The first and last, say, two thirds are each tight for the linearly interpolated paths, using a slightly longer proper interval for the bounds. Because these subintervals overlap, the full rescaled bridge is tight in the uniform topology and converges to the Kolmogorov bridge from $u_*$ to $v_*$.

The limit velocity is Brownian motion from $s_0$, conditioned on final velocity $s_1$ and on integral $a_1-a_0$, where $u_*=(s_0,a_0)$, $v_*=(s_1,a_1)$. Its support consists of all continuous velocities satisfying these constraints. Indeed the Gaussian residual obtained by subtracting regression on $(B_1,\int B)$ is a continuous linear projection onto the kernel of these two coordinates, independent of them. The support statement follows from full Wiener support and translation by the regression mean. A cubic Hermite area path joins $a_0$ to $a_1$ with the required endpoint derivatives. Adding a sufficiently large multiple of $t^2(1-t)^2$ makes it strictly positive, without changing either endpoint value or derivative. A small uniform neighborhood of its derivative therefore gives a positive probability of strictly positive area for the limiting bridge. This is an open event. The Portmanteau theorem and compactness give a uniform positive survival lower bound for all large $\ell$ and both scaled endpoints in $K$. Multiplying by the free density lower bound proves <a href="#middle" data-reference-type="eqref" data-reference="middle">[middle]</a>.

# Gluing

Take $n=N+2$, $m=\lfloor n/3\rfloor$, $\ell=n-2m$, and let $\mu_m^+$, $\widetilde\mu_m^+$ denote the two outer surviving endpoint measures. Then $$p_n^+(0,0)=\int \mu_m^+(du)\,\widetilde\mu_m^+(dv)\,p_\ell^+(u,Rv).$$ This is a pointwise identity: solve for two adjacent increments in the middle block, leaving the two outer blocks free, and rewrite the last block backward from the fixed terminal zero. The change of coordinates above has determinant of absolute value one. Its reversal gives the pre-law, and leaves the area tests unchanged.

For the upper bound each outer mass is $O(m^{-1/4})$ and the middle density is $O(\ell^{-2})$. For the lower bound restrict both endpoint integrations to $B_m$, where each mass is at least $c m^{-1/4}$. The scaled endpoints lie in a fixed compact positive-area set since $m/\ell$ stays bounded away from zero and infinity. Equation <a href="#middle" data-reference-type="eqref" data-reference="middle">[middle]</a> gives the required middle lower bound. Thus $p_n^+(0,0)\asymp n^{-5/2}$. The bridge condition $A_{n-1}=A_n=0$ is exactly $W_n=0$; the last two area tests are then automatic. Dividing by $p_n(0,0)\asymp n^{-2}$ proves the stated estimate for large $N$. For each remaining $N$, positivity of $f$ near zero gives positive bridge and survival densities: in the free area coordinates choose sufficiently small positive values, so all second differences are in that neighborhood. The constants can therefore cover these finitely many $N$ as well.

# Related Work

Dembo, Ding and Gao (Dembo, Ding, and Gao 2013) established the full finite-variance unconditioned order anticipated separately by Caravenna and Deuschel. For simple lattice increments, Aurzada, Dereich and Lifshits (Aurzada, Dereich, and Lifshits 2012) proved the bridge order and Donderwinkel and Kolesnik (Donderwinkel and Kolesnik 2026) found its precise equivalent. Gao, Liu and Yang (Gao, Liu, and Yang 2014) obtained the Gaussian upper bound and a lower bound with a logarithmic loss. The positive-bridge invariance theorem of Bär, Duraj and Wachtel (Bär, Duraj, and Wachtel 2023, Theorem 2) assumes lattice increments. Our argument uses an unrestricted bridge joining interior endpoints in a macroscopic middle interval; it does not identify a limiting constant or prove a lattice extension.

# AI Usage

OpenAI Dot developed the survival-weighted dyadic bound, used the reflected pre-integrated walk to retain the finite-variance outer survival order at both ends, and derived the interior bridge estimate and pointwise gluing.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original density assumptions, the cited finite-variance persistence and local limit theorems, the dyadic bound, the bridge support and tightness, and the density gluing at a fixed terminal state.





Aurzada, Frank, Steffen Dereich, and Mikhail Lifshits. 2012. “Persistence Probabilities for an Integrated Random Walk Bridge.” <https://arxiv.org/abs/1205.2895>.





Bär, Michael, Jetlir Duraj, and Vitali Wachtel. 2023. “Invariance Principles for Integrated Random Walks Conditioned to Stay Positive.” *The Annals of Applied Probability* 33 (1): 127–60. <https://doi.org/10.1214/22-AAP1811>.





Caravenna, Francesco, and Jean-Dominique Deuschel. 2007. “Pinning and Wetting Transition for (1+1)-Dimensional Fields with Laplacian Interaction.” <https://arxiv.org/pdf/math/0703434v1#page=8>.





———. 2008. “Pinning and Wetting Transition for (1+1)-Dimensional Fields with Laplacian Interaction.” *The Annals of Probability* 36 (6): 2388–2433. <https://doi.org/10.1214/08-AOP395>.





Dembo, Amir, Jian Ding, and Fuchang Gao. 2013. “Persistence of Iterated Partial Sums.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 49 (3): 873–84. <https://doi.org/10.1214/11-AIHP452>.





Donderwinkel, Serte, and Brett Kolesnik. 2026. “Sinaï Excursions: An Analogue of Sparre Andersen’s Formula for the Area Process of a Random Walk.” *Journal of Statistical Physics* 193: 11. <https://doi.org/10.1007/s10955-025-03560-4>.





Gao, Fuchang, Zhenxia Liu, and Xiangfeng Yang. 2014. “Conditional Persistence of Gaussian Random Walks.” *Electronic Communications in Probability* 19 (70): 1–9. <https://doi.org/10.1214/ECP.v19-3587>.




