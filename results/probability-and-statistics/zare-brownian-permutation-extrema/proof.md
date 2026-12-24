# Proof

# Statement

Zare [@zare] asked about the rank permutations of $(0,B(1),\ldots,B(n-1))$, for Brownian motion and for the bridge conditioned by $B(n)=0$:

> which permutations are the least/most likely and what are their probabilities? [@zare]

Denoncourt conjectured that matrix domination orders the ordinal probabilities for a density which is

> log-concave on $\mathbb{R}_{>0}$ and symmetric on $\mathbb{R}$. [@den Section 7, p. 21]

::: theorem
For $n\ge3$, ordinary maxima are precisely the two monotone rank sequences, of probability $2^{-(n-1)}$. Let $m=\lfloor n/2\rfloor$. Form an outer path by starting with the edge $\{1,n\}$, then adding edges $\{k+1,n-k+1\}$ and $\{k,n-k\}$ for $1\le k<m$. If $n=2m$, its two traversals are exactly the ordinary minima. If $n=2m+1$, append rank $m+1$ to either endpoint, yielding four minimizers. Bridge maxima are the rotations and reversals of the cycle of odd ranks increasing then even ranks decreasing. Bridge minima are those of the outer path closed by joining its endpoints (or by inserting rank $m+1$ between them for odd $n$). All probabilities are given by the explicit series below. Cases $n\le2$ are uniform, and bridge probabilities for $n=3$ are all $1/6$.
:::

# Gap representation and extremal matrices

Write $y_1<\cdots<y_n$ for rank-ordered values and $g_i=y_{i+1}-y_i$. Anchor $y_{\pi_1}=0$, where $\pi=(\pi_1,\ldots,\pi_n)$ is the chronological rank sequence. The linear map from positive gaps to values has absolute determinant one by successive differences with a fixed anchor. Let $H$ be the path through the ranks in chronological order, or its closure to a cycle for the bridge. Set $d=n-1$ and $$Q_{ij}=\#\{\{u,v\}\in H:u<v,\ u\le i\le j<v\},\qquad i\le j,$$ extended symmetrically. The energy is $g^TQg=\sum_{\{u,v\}\in H}(y_v-y_u)^2$. The probability is $$p(H)=c(2\pi)^{-d/2}\int_{g_i>0} e^{-g^TQg/2}\,dg ,$$ with $c=1$ for ordinary motion and $c=\sqrt n$ for the bridge (divide the product increment density by the $N(0,n)$ density at zero). Strict entrywise increase of $Q$ strictly decreases the integral, as already known for ordinary Gaussian walks [@den]. The second differences $$Q_{u,v-1}-Q_{u-1,v-1}-Q_{u,v}+Q_{u-1,v}$$ recover the edge multiplicities (outside indices zero).

Every path crosses each rank cut, so $Q_{ii}\ge1$ and the monotone path uniquely realizes $Q=I$. For cycles, $Q_{ii}\ge2$ by parity, and $Q_{i,i+1}\ge1$ because deleting vertex $i+1$ leaves a connected path. The edges $\{1,2\},\{n-1,n\}$ and $\{i,i+2\}$, $1\le i\le n-2$, attain these lower bounds and zero entries elsewhere. This is the stated maximum cycle.

For minima, degree two gives $Q_{ij}\le 2\min(i,n-j)$. If $i+j=n$ and $i<j$, the bound decreases to $2i-1$, since saturating all outer vertices would disconnect the nonempty middle. The outer path on the $k$ lowest and $k$ highest ranks has endpoints $k,n-k+1$ and all $2k-1$ edges crossing between the two outer sets, by induction. Hence it attains the balanced noncentral bounds. If $i+j<n$ and $i<m$, ranks $1,\ldots,i$ have degree two and both neighbors among the highest $i+1$ ranks. This attains $2i$; reflect for $i+j>n$. For even $n$ its central diagonal has all $n-1$ edges crossing the cut, the maximal possible count for a path. Thus it simultaneously attains every upper bound and is unique as an undirected graph.

For odd $n$, appending the center to either endpoint affects only the two central diagonals, giving $(2m,2m-1)$ or $(2m-1,2m)$. No path attains $2m$ in both, as this would leave the center isolated. Every path is therefore dominated by one of these two, whose integrals agree by reflection of ranks and reversal of gaps. All other paths have a strict entry. Closing the even path by its central edge, or adding the two edges through the center in the odd case, attains the cycle bounds on the central diagonals as well. Recovery of edges from $Q$ proves uniqueness for each optimal undirected cycle, and all its $2n$ chronological traversals have the same energy. The ordinary monotone probabilities follow by independent increment signs.

# An explicit probability series

Let $M=\max_{ij}Q_{ij}$ and $x$ lie in the standard $(d-1)$-simplex: $x\ge0$, $\sum x_i=1$. Then $1/d\le x^TQx\le M$. Set $$R(x)=\sum_{i,j}(1-Q_{ij}/M)x_ix_j,\qquad
 R(x)^k=\sum_{|\nu|=2k}a_{k,\nu}x^\nu.$$ The coefficients are nonnegative. Substituting $g=sx$ and integrating $s$ gives a radial factor $2^{d/2-1}\Gamma(d/2)(x^TQx)^{-d/2}$. Expanding the last factor and integrating the monomials yields $$p(H)=\frac{c\Gamma(d/2)}{2\pi^{d/2}M^{d/2}}
 \sum_{k=0}^\infty\frac{(d/2)_k}{k!}
 \sum_{|\nu|=2k}a_{k,\nu}\frac{\prod_i\nu_i!}{(2k+d-1)!}.$$ This applies also to the extremizers. Put $r_0=1-1/(dM)$ and $\theta=(1+r_0)/2$. The omitted tail after term $K$ is at most the prefactor times $$\frac{(r_0/\theta)^{K+1}}{(d-1)!}(1-\theta)^{-d/2}.$$ Indeed $0\le R\le r_0$ and $r_0^k\le(r_0/\theta)^{K+1}\theta^k$ for $k>K$. This is an explicit convergence certificate, not a dimension-uniform complexity bound.

# The conjecture for log-concave step densities

Take the continuous positive even density $f(t)=C\exp(-64(|t|-1)^2)$. It is strictly log-concave on the positive half-line. For $\pi=1432$ and $\tau=1423$ the upper triangles in order $11,12,13,22,23,33$ are $(1,1,1,2,1,2)$ and $(1,1,1,3,2,2)$ respectively. Yet, writing $A,B,C'$ for independent magnitudes with fair signs, the rank events require respectively signs $+,-,-$ with $A>B+C'$, and signs $+,-,+$ with $A>B>C'$. The latter has probability $1/48$. The former is impossible when all three magnitudes are in $[3/4,5/4]$. Each magnitude lies outside this interval with probability at most $e^{-3}/2$: the numerator is at most $2\int_{1/4}^\infty e^{-64u^2}du\le e^{-4}/16$, and the normalizing denominator is at least $\int_0^{1/8}e^{-64u^2}du\ge e^{-1}/8$. Thus $P(f,\pi)\le3e^{-3}/16<1/48$. This refutes the literal conjecture.

For symmetric globally log-concave $f>0$, set $h(t)=-\log(f(t)/f(0))$ for $t\ge0$. This is convex nondecreasing. Define $w_{ii}=h(g_i)$ and for $i<j$ $$\begin{aligned}
 w_{ij}={}&h(y_{j+1}-y_i)-h(y_{j+1}-y_{i+1})\\
 &-h(y_j-y_i)+h(y_j-y_{i+1}).
\end{aligned}$$ Convex increments imply $w_{ij}\ge0$. Telescoping first in $j$, then $i$, gives $h(y_v-y_u)=\sum_{u\le i\le j<v}w_{ij}$. Thus the total log-density energy is $\sum_{i\le j}Q_{ij}w_{ij}$ and entrywise order yields the claimed probability order, for ordinary or bridge laws. For compact support, when the larger-$Q$ graph has positive density, every interval associated with a positive smaller-$Q$ entry lies inside an edge interval of the larger graph. All necessary $h$ values are finite and the same proof applies with zero coefficients omitted. When the larger graph has zero density, the comparison is trivial. The bridge normalizer $f^{*n}(0)$ is finite and positive for a nondegenerate symmetric log-concave density. Strictly convex $h$ on positive arguments with $f>0$ gives strict comparison and all the same extremizers.

# Related Work

Rank-gap transformations and ordinary Gaussian level-matrix comparison are established [@elm; @den]; Aubrun's comment to [@zare] gives the monotone maximum. The deterministic minimum- and maximum-energy one-dimensional tour solutions [@tspmin; @tspmax] already identify the cycle shapes. We apply the gap-matrix bounds to simultaneous probability extrema and give the explicit probability series. The restricted pinned $n=4$ case has an existing Left to Solve submission [@lts]; it is not counted as new. Denoncourt's separate computational complexity conjecture is not considered.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the mathematical argument, checked the source literature, and prepared this note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent mathematical review by OpenAI Dot checked the proof, source scope, and priority limitations. No formal proof or external referee is claimed.
