::: slopquestion
With high probability $\operatorname{simp}(\mathbf D_n)$ contains a vertex adjacent to all others.
:::

Let $(X_i,Y_i)_{i=1}^n$ be independent uniform points of $[0,1]^2$. The model of [@rsz] has arc $i\to j$ for $i\ne j$ exactly when $X_i+Y_j\ge1$. Write $G_n=\operatorname{simp}(\mathbf D_n)$, the underlying simple graph, and $U_n$ for its number of universal vertices. All equalities among the continuous coordinates relevant below may be ignored as null events. Let $H_n=\sum_{j=1}^n1/j$.

::: theorem
**Theorem 1**. *For every $n\ge1$, $$\Pr(U_n=0)\le 4^{-n}\binom{2n}{n},\qquad \mathbb E U_n=H_n .$$ Moreover, $$\Pr(U_n=0)\sim\frac1{\sqrt{2\pi n}}.$$ Let $m_j$ be the sum of weights of Dyck paths of length $2j$ with up weights $1$ and down weight $h-\tfrac12$ from height $h$, and $M(z)=\sum_{j\ge0}m_jz^j$ with $m_0=1$. Then exactly $$\Pr(U_n=0)=\frac{[z^n]\{M(z)/(1+zM(z)/2)\}}{(2n-1)!!}.$$*
:::

In particular the conjecture holds. The series in the exact formula is formal.

# Folding and the elementary bound {#folding-and-the-elementary-bound .unnumbered}

Call a point upper if $X_i+Y_i>1$, lower otherwise. The upper vertices form a clique: nonadjacency between two of them would imply that the sum of their four coordinates is below $2$. Reflect each upper point to $(1-Y_i,1-X_i)$ and color it blue, and leave each lower point unchanged and color it red. The resulting points are iid uniform on $T=\{(a,b):a,b>0,\ a+b<1\}$, independently colored by fair coins. An upper vertex and a lower vertex are nonadjacent iff the red point is strictly southwest of the folded blue point. Thus there is an upper universal vertex iff there is a blue coordinatewise minimum among the pooled points: if a blue point has no red point below it then every minimal point below it is blue. Let $K_n$ count these pooled minima. Conditional on the points, no upper universal vertex means precisely that all minima are red, so its probability is $2^{-K_n}$.

For sorted first coordinates $a_1<\cdots<a_n$, write the second coordinates as $b_i=(1-a_i)V_i$ with iid uniform $V_i$ independent of the $a_i$. Every lower record of $V_i$ is a lower record of $b_i$, hence the number $R_n$ of records of $V_i$ is at most $K_n$. The classical independent insertion-rank law for continuous iid samples gives $$\mathbb E2^{-K_n}\le\mathbb E2^{-R_n}
=\prod_{i=1}^n(1-\tfrac1{2i})=4^{-n}\binom{2n}{n}.$$ Indeed insertion ranks are independent uniforms on $\{1,\ldots,i\}$ by their bijection with permutations. This alone proves Conjecture 28.

# Weighted matchings and the exact law {#weighted-matchings-and-the-exact-law .unnumbered}

Represent a folded point $(a,b)\in T$ by the interval $[a,1-b]$. Its endpoints have the distribution of the ordered values of two independent uniform numbers. Their $2n$ joint ranks therefore define a uniform perfect matching on $[2n]$ (each matching has $2^n n!$ endpoint labelings). A coordinatewise minimum is exactly an interval maximal under inclusion, i.e. a nonnested arc.

Read the endpoints in order, opening and closing arcs. The resulting path is Dyck; at a down step from height $h$, one may close any of the $h$ open endpoints. The closed edge is nonnested exactly when its opener is the oldest still open: any earlier open endpoint otherwise encloses it. Thus the sum of $q^{K_n}$ over matchings is the weighted-Dyck moment with down weight $h-1+q$. This is the known associated-Hermite matching statistic of Drake [@drake Theorem 1.2]. At $q=1/2$ it is $m_n$, and the matching normalization is $(2n-1)!!$. In particular $\Pr(\text{no upper universal})=m_n/(2n-1)!!$.

On this event all inclusion-maximal intervals are red, so every blue interval belongs to a maximal red interval. Two red vertices are adjacent exactly when their intervals are disjoint, and a red vertex and blue vertex are nonadjacent exactly when the red interval contains the blue interval. A red universal on this event must be disjoint from all other red intervals and contain no blue. Any blue overlapping it lies in a maximal red interval, necessarily this very red interval, which is impossible. Conversely a red interval disjoint from every other interval is universal. Therefore no universal at all is equivalent to all maximal intervals being red and no interval being disjoint from every other interval.

Decompose each matching uniquely into consecutive indecomposable blocks at returns of the Dyck path to height zero. An interval is disjoint from all others iff it is a singleton block of two consecutive endpoints: neither an endpoint inside it nor an endpoint straddling it can occur. The weights $2^{-K_n}$ multiply across blocks, and a singleton has weight $1/2$. If $C(z)$ is the weighted indecomposable series, then $M=1/(1-C)$ and the series forbidding singletons is $1/(1-C+z/2)=M/(1+zM/2)$. This establishes the exact finite law.

# Sharp asymptotic {#sharp-asymptotic .unnumbered}

Use association parameter $c=q-1$, so $c=-1/2$ in our application. In Askey--Wimp's normalization [@aw Section 4], the associated Hermites satisfy $$H_{k+1}(x;c)=2xH_k(x;c)-2(k+c)H_{k-1}(x;c)$$ with $H_{-1}=0,H_0=1$. DLMF [@dlmf Eqs. 18.30.13--15] gives their orthogonality weight $|U(c-\tfrac12,i\sqrt2 x)|^{-2}$, of total mass $\sqrt\pi\,\Gamma(c+1)$ for $c>-1$. Rescaling to $P_k(t;c)=2^{-k/2}H_k(t/\sqrt2;c)$ gives monic recurrence $$tP_k=P_{k+1}+(k+c)P_{k-1},
\quad
 w_c(t)=\frac{|U(c-\tfrac12,it)|^{-2}}{\sqrt{2\pi}\Gamma(c+1)}$$ for the normalized probability density. Here $U$ is the parabolic-cylinder function. Iterating multiplication by $t$ from $P_0$ and integrating leaves exactly the returning paths, so the $2n$-th moment $\mu_{2n}(c)$ has down weight $h+c$. In particular $m_n=\mu_{2n}(-1/2)$. This verifies the association shift and normalization.

DLMF [@dlmf Eq. 12.9.1] applies along the imaginary axis and gives $$U(c-\tfrac12,it)=e^{t^2/4}(it)^{-c}(1+O(t^{-2})),
\qquad
 w_c(t)\sim\frac{|t|^{2c}e^{-t^2/2}}{\sqrt{2\pi}\Gamma(c+1)}$$ as $|t|\to\infty$. To pass to moments, for any $\varepsilon>0$ the two density tails outside a fixed $[-L,L]$ are between $1\pm\varepsilon$ times their equivalents. The true integral on the compact interval is at most $L^{2n}$; the analogous comparison integral there is also exponentially bounded for sufficiently large $n$. Both are negligible relative to the gamma integral by Stirling's formula. Letting $\varepsilon$ tend to zero thus yields $$\mu_{2n}(c)\sim
 \frac{2^{n+c}\Gamma(n+c+1/2)}{\sqrt\pi\,\Gamma(c+1)}.$$ Divide by $(2n-1)!!=2^n\Gamma(n+1/2)/\sqrt\pi$ to conclude $$\Pr(\text{no upper universal})\sim (2\pi n)^{-1/2}.$$

For $n\ge2$, a lower universal contributes a negligible correction: conditioned on $(X,Y)=(x,y)$ a vertex has nonneighbors in a rectangle of area $p=(1-x)(1-y)$, so after substituting $a=1-x,b=1-y$, $$\mathbb E U_n^{\rm lower}=n\int_{\substack{0<a,b<1\\a+b>1}}(1-ab)^{n-1}\,da\,db
 \le n\left(\frac8{(n-1)^2}+e^{-(n-1)/4}\right).$$ On $a\le1/2$, the $b$-interval has length $a$ and $b\ge1/2$, giving at most $\int_0^\infty ae^{-(n-1)a/2}da=4/(n-1)^2$; the $b\le1/2$ region is symmetric and the remainder has $ab\ge1/4$. Thus the difference between the two failure probabilities is $O(n^{-1})$ by Markov. Finally the same integral over the full square gives $$\mathbb E U_n=n\int_0^1\int_0^1(1-ab)^{n-1}\,da\,db
 =\int_0^1\frac{1-(1-b)^n}{b}\,db=H_n.$$

# Checks, related work and scope {#checks-related-work-and-scope .unnumbered}

Exact enumeration of all colored perfect matchings for $n=1,\ldots,5$ gave failure counts $0/2,3/12,24/120,306/1680,5040/30240$, agreeing with the displayed formula. The record and planar extrema framework is classical [@bns]; the matching moment and associated-Hermite density are precisely the cited known work [@drake; @aw]. Reilly et al. [@rsz] study directed out-domination separately; our result concerns the underlying simple graph only. Their Proposition 30 also uses a related harmonic integral in a different context. No claim is made for independent-edge graphs or nonuniform weights. A same-scope solution was not found in the priority searches of current literature, MathNotSlop, Left to Solve, VibeMathed, and Eve's mathematics corpus; this is not an absolute firstness claim.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent found the folding and interval representation, derived the exact weighted-matching enumeration, and verified the special-function normalization and small exact cases. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the mathematical mechanism and source statement before preparation of this packet. The underlying associated-Hermite identities are explicitly credited.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
