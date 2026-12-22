# Original question

For a real Brownian motion $B$ and a Brownian sheet $W$, define two processes with values in $C_0[0,\infty)$: $$M_t(x)=B_{t+x}-B_t,\qquad
 U_t(x)=e^{-t/2}W(e^t,x).$$ Here $C_0$ denotes continuous paths starting at zero. For either process, the capacity of a set is the probability that the process visits it before an independent mean-one exponential clock $E$. Write $C_M,C_U$ for the two capacities. Both processes have Wiener marginals. Pitman and Tang (Pitman and Tang 2014, 2015) ask:

> “Is there any relation between the two capacities $\mathrm{Cap}_X$ and $\mathrm{Cap}_{MW}$ on Wiener space?” *[Pitman–Tang, Open Problem 4.2(1), 2014 preprint](https://arxiv.org/pdf/1411.0041v1#page=24); [Open Problem 2(1), published p. 84, 2015](https://www.columbia.edu/~wt2319/Patterns.pdf).*

In the question, $\mathrm{Cap}_X$ refers to the Ornstein–Uhlenbeck capacity denoted by $\mathrm{Cap}_{OU}$ in the preceding definition; no separate first capacity is defined there.



**Theorem 1**. *The joint range of $(C_M,C_U)$ on $F_\sigma$ sets depending only on $[0,1]$ is the entire square $[0,1]^2$. On closed sets depending only on $[0,1]$ the joint range is exactly $[0,1)^2\cup\{(1,1)\}$.*



Thus neither capacity dominates the other, even at the level of which sets have capacity zero. No restriction on the numerical pair is possible on general $F_\sigma$ sets. This does not address the separate question about Dirichlet forms or comparisons for particular path patterns.

# Moving-window hits and Ornstein–Uhlenbeck polarity

For $0<a\le 1/2$, let $F_a=\{w:w(x)\ge0\text{ for }0\le x\le a\}$ and put $F_*=\bigcup_{k\ge2}F_{1/k}$. The Brownian minimum on $[0,T]$ is attained at a unique interior time almost surely. Starting the moving window at this minimum gives membership in $F_*$ for some $1/k$ shorter than the interval remaining after the minimum. Taking all positive rational $T\le1$ gives $C_M(F_*)=1$. On $[0,1]$, reversal about the final level shows that the minimum falls in the first half with probability $1/2$; hence $C_M(F_{1/2})\ge e^{-1/2}/2$.

On the other hand, the covariance of $U$ is $\mathbf E[U_t(x)U_s(y)]=e^{-|t-s|/2}\min(x,y)$. Set $x_n=2^{-n^2}$. The processes $$V_n(t)=\frac{U_t(x_n)-U_t(x_{n+1})}{\sqrt{x_n-x_{n+1}}}$$ are independent stationary variance-one real OU processes by independence on disjoint spatial strips of the sheet. For each fixed $L$, the event $\sup_{t\le L}V_n(t)<-2$ has a fixed positive probability. Indeed a real OU process has the representation $e^{-t/2}(\xi+\beta(e^t-1))$ with independent standard Gaussian $\xi$ and Brownian motion $\beta$; take $\xi$ sufficiently negative and $\beta$ bounded by 1 in absolute value up to $e^L-1$. The same representation and Doob’s inequality give $$\mathbf E\sup_{t\le L}
 \frac{|U_t(x_{n+1})|^2}{x_n}
 \le C_L \frac{x_{n+1}}{x_n}.$$ The right side is summable. Thus the remainder in $U_t(x_n)/\sqrt{x_n}
 =\sqrt{1-x_{n+1}/x_n}\,V_n(t)+U_t(x_{n+1})/\sqrt{x_n}$ vanishes uniformly on $[0,L]$, while infinitely many $V_n$ are uniformly negative there. Intersecting over integer $L$ shows that every slice $U_t$ takes negative values arbitrarily near zero. In particular $C_U(F_*)=0$.

# The opposite polarity

Choose real smooth functions $f_1,f_2$ with disjoint compact supports in $(0,1)$ and unit $L^2$ norms. Put $$\Phi(w)=\left(-\int f_1'(x)w(x)\,dx,\
                  -\int f_2'(x)w(x)\,dx\right).$$ This is a continuous map. Under Wiener measure its coordinates are the two orthonormal Wiener integrals, so $\Phi(M_t)$ has standard planar Gaussian density at each fixed $t$. Over the moving window its coordinates are $-\int f_i'(s-t) B_s\,ds$, which are continuously differentiable in $t$ by differentiating the smooth compact kernels. In contrast $Z_t=\Phi(U_t)$ is stationary planar OU, with scalar drift $-Z_t/2$, by its Gaussian covariance $e^{-|t-s|/2}I_2$.

Let $K$ be the middle-thirds Cantor set placed on the horizontal axis in the plane and $\alpha=\log 2/\log 3$. Its $h$-neighborhood has area $O(h^{2-\alpha})$; its usual Cantor measure $\nu$ satisfies $\nu(B(z,r))\le C r^\alpha$ uniformly in $z,r$. Both statements follow by counting level intervals of length comparable to $h$ or $r$; each interval has mass $2^{-n}$ at level $n$, and a ball of comparable length meets only a bounded number of such intervals. If $\Phi(M)$ has derivative bounded by $D$ on $[0,L]$ and hits $K$, a mesh value of width $h$ lies within $Dh$ of $K$. The union bound and bounded one-time densities give probability $O_{D,L}(h^{1-\alpha})$. Let $h\downarrow0$ and then $D,L\to\infty$. The same argument applies to every positive rescaling and translate of $K$. In particular $\Phi^{-1}(K)$ is closed and $C_M$-polar.

We record the positive-hit argument in a form that also applies after rescaling. Suppose a continuous planar Markov process on $[0,1]$ has one-time densities bounded above and bounded away from zero on the 1-neighborhood of $K$ at times in $[1/2,1]$. Suppose, for $x,y$ in that neighborhood and $s,t\in[1/2,1]$, $s<t$, its transition density is bounded by $$C(t-s)^{-1}\exp(-c|x-y|^2/(t-s)).$$ Convolve $\nu$ with a smooth probability mollifier supported in the radius-$\varepsilon$ ball, $0<\varepsilon\le1$, and write $\psi_\varepsilon$ for the resulting density. The convolved measures obey the same ball-mass estimate, by averaging translates. Splitting into rings of width $\sqrt{t-s}$ gives $$\sup_x \int e^{-c|x-y|^2/(t-s)}\psi_\varepsilon(y)\,dy
 \le C'(t-s)^{\alpha/2}.$$ The variable $\int_{1/2}^1\psi_\varepsilon(Z_t)\,dt$ has mean bounded below and second moment bounded above: the two-time expectation is at most $C''(t-s)^{-1+\alpha/2}$, an integrable bound. Cauchy–Schwarz gives positive probability uniformly in $\varepsilon$ of entering the closed $\varepsilon$-neighborhood of $K$. Taking nested neighborhoods and using continuity on the compact time interval gives a hit of $K$.

The stationary planar OU transitions meet these bounds because their mean and scalar variance at lag $t$ are $e^{-t/2}x$ and $1-e^{-t}$, respectively. The mean differs from $x$ by $O(t)$ on bounded sets, so the Gaussian density has the asserted bound. We conclude $C_U(G)>0$ for the closed set $G=\Phi^{-1}(K)$.

# An immediate hit for OU

Set $$K_*=\bigcup_{n\ge1}\ \bigcup_{y\in 2^{-n}\mathbb Z^2}
                   (y+2^{-n}K),\qquad G_*=\Phi^{-1}(K_*).$$ This is $F_\sigma$ and $C_M(G_*)=0$ by the translated and rescaled polarity result. Fix $D\ge1$. For any starting state $z$ with $|z|\le D$, take a dyadic $r$ with $r(D+2)\le1$, and $y\in r\mathbb Z^2$ with $|z-y|\le r$. Consider $\widehat Z_v=(Z_{r^2v}-y)/r$, $0\le v\le1$. Its mean differs from $(z-y)/r$ by $O(rD)$, and its scalar variance is $(1-e^{-r^2v})/r^2$, comparable to $v$. Its marginal density is therefore uniformly bounded above and bounded away from zero on the 1-neighborhood of $K$ for $v\in[1/2,1]$. At lag $t\le1$, the transition variance is comparable to $t$. Starting at $x$ in that neighborhood, the mean shifts by $(e^{-r^2t/2}-1)(x+y/r)$, of size $O(t)$ uniformly because $r|y|$ is bounded. The preceding occupation argument gives a common $p>0$ for a hit of $K$ in the scaled block. Thus at every starting state of norm at most $D$, the original OU hits $K_*$ over the next $r^2$ time units with probability at least $p$.

By the Markov property on consecutive deterministic blocks, the probability of no hit by $T$, with all block-start states bounded by $D$, is at most $(1-p)^{\lfloor T/r^2\rfloor}$. The remaining probability is at most $\Pr(\sup_{t\le T}|Z_t|>D)$. First send $r\downarrow0$ and then $D\to\infty$. This gives a hit arbitrarily near zero almost surely, and so $C_U(G_*)=1$.

# Tuning the two capacities

For the moving window let $Q_t=B_{t+1}-B_{t+3/4}$. Let $H$ be its infimum over times $0\le t\le E$ with $M_t\in F_*$. There are such times almost surely, and $H$ is finite by continuity of $Q$. In a deterministic block $[b,b+1/16]$ all such $Q_t$ contain the same independent Gaussian increment $D_b=B_{b+1}-B_{b+13/16}$. Condition on $E$ and the white noise outside this increment’s interval. All residuals $Q_t-D_b$, and membership in $F_*$ throughout the block, are measurable for that conditioning: membership uses increments no later than $b+1/16+1/2$. The block infimum is either $+\infty$ for no admissible time, or $D_b$ plus a finite conditional constant. It has no finite atoms. The minimum over the finitely many blocks that meet $[0,E]$ has no atoms either, since a finite atom would be an atom for some block in the countable deterministic partition.

For OU, add a third smooth unit kernel orthogonal to $f_1,f_2$, and let $Q_t$ be its Wiener integral on $U_t$. It is an OU coordinate independent of the other two. Write $Q_t=e^{-t/2}\xi+V_t$, with its initial standard Gaussian $\xi$ independent of $V$, the other coordinates, and $E$. Conditional on those objects, the infimum over $0\le t\le E$ with $U_t\in G_*$ is finite and a strictly increasing function of $\xi$: an increase $\Delta>0$ in $\xi$ raises every tested value by at least $e^{-E/2}\Delta$. This infimum also has no atoms.

The two infima are measurable: a strict level test is a countable union of closed level and membership tests on compact time intervals, with $t\le E$ also closed. The zero probability of equality at any specified level means that intersecting $F_*,G_*$ with the respective coordinate half-space $\{Q\le c\}$ realizes a capacity equal to the CDF of the corresponding infimum at $c$. These CDFs are continuous and tend to 0 and 1 at the two ends of the real line. The endpoints themselves use the empty set and $F_*$ or $G_*$. Every such intersection remains $F_\sigma$ and polar for the other process. Taking the union of an MW-tuned set and an OU-tuned set therefore realizes an arbitrary pair in $[0,1]^2$.

For the closed range, the closed sets $F_{1/k}$ increase to $F_*$, and finite unions of the $\Phi^{-1}(y+rK)$ increase to $G_*$. Each therefore has closed approximants with the nonzero capacity as close to one as desired. On any fixed closed approximant, the same tuning proof gives no finite atoms in the infimum, now allowing $+\infty$ for no admissible time. Its continuous CDF tends at $+\infty$ to the baseline capacity. Consequently any $(a,b)$ with $a,b<1$ is obtained by tuning two sufficiently large closed approximants and taking a finite union. The whole space gives $(1,1)$. Finally, a closed set with capacity one must be hit arbitrarily near time zero almost surely. By continuity its time-zero membership has probability one, so the other capacity is also one by the common initial law.

# Related Work

Fukushima’s Wiener-space capacity gives the classical quasi-sure interpretation of the OU process (Fukushima 1984). Pitman and Tang introduced the comparison (Pitman and Tang 2015). Our method exploits the processes’ different projection regularities and tunes capacities on polar sets.

# AI Usage

OpenAI Dot developed both polarity constructions, the rescaled occupation estimate, the joint-range argument and the written proof.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, both polarity arguments, hit amplification and atomless tuning, and supplied the closed-range approximation.





Fukushima, Masatoshi. 1984. “Basic Properties of Brownian Motion and a Capacity on the Wiener Space.” *Journal of the Mathematical Society of Japan* 36 (1): 161–76. <https://doi.org/10.2969/jmsj/03610161>.





Pitman, Jim, and Wenpin Tang. 2014. “Patterns in Random Walks and Brownian Motion.” <https://arxiv.org/abs/1411.0041>.





———. 2015. “Patterns in Random Walks and Brownian Motion.” In *In Memoriam Marc Yor—séminaire de Probabilités XLVII*, 2137:49–95. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/978-3-319-18585-9_4>.




