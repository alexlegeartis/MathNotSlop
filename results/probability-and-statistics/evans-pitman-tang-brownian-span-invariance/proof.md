# Original questions

For $w\in C[0,1]$, write $$S(w)=\{t-s:0\le s\le t\le1,\ w(t)=w(s)\}.$$ Evans, Pitman and Tang asked the following for the span set of standard one-dimensional Brownian motion $B$.

> “Is the random set $\operatorname{Span}^{[0,1]}(1)$ the closure of its interior almost surely?” *[Evans–Pitman–Tang, Open Problem 2.11(1) (2015)](https://arxiv.org/pdf/1506.02021v1#page=16)*

For a simple symmetric walk $Z=(Z_i)_{i\ge0}$, let $$K_N(Z)=\{k:0\le k\le N,\ Z_{i+k}=Z_i
                 \text{ for some }0\le i\le N-k\}.$$ The same authors conjectured that $N^{-1}K_N(Z)$ converges in law to $S(B)$ for the Hausdorff metric. They also asked for convergence in probability in Knight’s dyadic coupling, with $2^{2n}$ steps of size $2^{-n}$. These are [Conjectures 2.15 and 2.16 of the 2015 preprint](https://arxiv.org/pdf/1506.02021v1#page=17). In the journal article the three statements are Open Problem 3.8(1) and Conjectures 3.12 and 3.13 (Evans, Pitman, and Tang 2017); the step count in the coupling is as in (3.11)–(3.12).

# Brownian spans with strict sign changes

For $0<h<1$, let $m(h)$ and $M(h)$ be the minimum and maximum of $B(s+h)-B(s)$ for $0\le s\le1-h$. Define $$I=\{h\in(0,1):m(h)<0<M(h)\}.$$ Both extrema are continuous in $h$, as is seen by writing $s=(1-h)r$, $0\le r\le1$. Hence $I$ is open. The intermediate value theorem gives $I\subseteq S(B)$, and $S(B)$ is compact by projection of the compact set of equal-value pairs.



**Theorem 1**. *Almost surely $S(B)=\overline I$ and $S(B)\setminus I$ has Lebesgue measure zero. In particular $S(B)$ is the closure of its interior and its boundary has measure zero.*



#### Extrema at distinct times have distinct heights.

Almost surely the path oscillates on either admissible side of every deterministic rational time, including the endpoints $0,1$. This follows from immediate Brownian oscillation, stationary increments, time reversal on a deterministic interval, and a countable intersection. In particular, every open subinterval of $(0,1)$ has a local maximum: the maximum on a smaller rational closed subinterval cannot be at either endpoint. Neither $0$ nor $1$ is a one-sided local extremum.

If two distinct interior local extrema have equal height, choose separated rational intervals $[a,b]$, $[c,d]$, with $b<c$, in whose interiors the extrema occur and on which they attain the indicated maximum or minimum. The first height is measurable from the path up to $b$. The second is $B_b+(B_c-B_b)$ plus an extremum of the increments on $[c,d]$ relative to $B_c$. The middle increment is a nondegenerate Gaussian independent of both the past through $b$ and the increments on $[c,d]$, jointly. Equality for each of the countably many choices of intervals and extremum signs has probability zero.

#### Every span is a limit of strict sign changes.

Work on this full-probability event and also assume $B_0\ne B_1$. No $0<h<1$ has all its shifted increments zero: a local maximum in $(0,1-h)$ would translate to a distinct local maximum at the same height. Now take $h_0\in S(B)\cap(0,1)$ and a nonzero increment of length $h_0$. Its base time can be moved to the interior of $(0,1-h_0)$, and its strict sign then persists for every length near $h_0$. If $h_0\notin\overline I$, all shifted increments throughout a neighborhood of $h_0$ must have that same weak sign.

Let $s_0,t_0$ be an equal-value pair at distance $h_0$. Vary $s$ and $t$ independently in small relative neighborhoods of $s_0,t_0$ in $[0,1]$; then $t-s$ lies in the preceding neighborhood. For the nonnegative sign this gives $B(t)\ge B(s)$ throughout the product of neighborhoods. Equality at the chosen pair forces $s_0$ to be a local maximum and $t_0$ a local minimum of the same height. For the other sign the roles reverse. Either conclusion is impossible by distinct heights or endpoint oscillation. The duration $1$ is absent since $B_0\ne B_1$.

Finally the path has both an increasing pair and a decreasing pair. If every increment of a given small length $h$ were nonnegative, iterate $h$-steps from the first time of the decreasing pair until within $h$ of its second time. This would bound the strict decrease by the modulus of continuity at $h$. Iterating from the increasing pair rules out all increments being nonpositive. Thus all sufficiently small $h>0$ belong to $I$. Compactness now gives $S(B)=\overline I$.

#### Null boundary.

For each fixed $0<h<1$, write $B(t)=b(t)+tG$ with $b$ a standard Brownian bridge independent of $G=B(1)\sim N(0,1)$. Conditional on $b$, each of $m(h),M(h)$ is the corresponding bridge extreme plus $hG$. Neither is zero with positive probability. By Tonelli the set where either extreme vanishes is almost surely Lebesgue null. It contains $S(B)\setminus I$ apart from endpoints.

# Random walk limits



**Theorem 2**. *The compact sets $N^{-1}K_N(Z)$ converge in law to $S(B)$ in the Hausdorff metric. In Knight’s dyadic coupling they converge almost surely. Jointly with the corresponding set convergence, the measures $$\nu_N=\frac{2}{N}\sum_{k\in K_N(Z)}\delta_{k/N}$$ converge weakly to Lebesgue measure restricted to $S(B)$, in law or almost surely, respectively.*



#### A deterministic approximation argument.

Suppose paths $w_N$ are linearly interpolated from $w_N(i/N)=a_N Z_i^{(N)}$ with $a_N>0$ and integer steps $Z_{i+1}^{(N)}-Z_i^{(N)}=\pm1$, and converge uniformly to a path with the properties just established. A converging subsequence of the endpoint pairs of any discrete spans gives an equal-value pair of the limit path. This proves that the largest distance from $N^{-1}K_N$ to $S(B)$ tends to zero.

For the other direction, fix $h\in I$ and two interior base times witnessing its opposite signs. Take $k_N=2\lfloor Nh/2\rfloor$ and grid base times tending to the witnesses, so that each index plus $k_N$ is at most $N$ for large $N$. Uniform convergence gives opposite strict signs of the two integer differences of length $k_N$. When the base index increases by one, the difference changes by $-2,0,$ or $2$ and remains even. It must hit zero between the witnesses. Thus $k_N\in K_N$ eventually. Since $I$ is dense in the compact $S(B)$, a finite net from $I$ gives the other Hausdorff bound. This argument also applies along subsequences of $N$.

#### The stochastic couplings.

Donsker’s theorem and Skorokhod representation give the requisite almost-sure uniform convergence for a coupling with the original walk marginals and Brownian limit. Thus the original sets converge in law. These random compact sets are measurable; for the limiting set, intersection with any fixed nonempty compact duration set is tested by minimizing $|B(t)-B(s)|$ over compact admissible pairs.

For Knight’s embedding (Knight 1962), the $n$-th walk is generated by successive Brownian exits by displacement $2^{-n}$. The inter-exit times at each $n$ are independent with the law of $2^{-2n}\sigma$, where $\sigma$ is the exit time from $(-1,1)$ of Brownian motion started at zero. It has mean one by the stopped square martingale, and finite second moment: from any point inside the interval there is a uniform positive probability to exit within one time unit, giving a geometric bound at integer times. Write $T_{n,k}$ for the $k$-th exit and $N=2^{2n}$. Kolmogorov’s maximal inequality gives $$\mathbb P\!\left(\max_{k\le N}|T_{n,k}-k/N|>\varepsilon\right)
 \le \frac{\operatorname{Var}(\sigma)}{N\varepsilon^2}.$$ Summability in $n$, Borel–Cantelli, and continuity of $B$ give almost-sure uniform convergence of the actual embedded walk paths after interpolation. The deterministic argument applies directly.

#### Counting measures.

For each $h\in I$ the even grid point $k_N(h)=2\lfloor Nh/2\rfloor$ belongs to $K_N$ eventually. For $h\notin S(B)$ it is eventually absent by the upper Hausdorff bound. The preceding nullity result thus gives $$\mathbf{1}_{\{k_N(h)\in K_N\}}\ \longrightarrow\
 \mathbf{1}_{\{h\in S(B)\}}\quad\text{for almost every }h .$$ Integrate against a continuous $f$. The resulting step-function integrals differ from $\int f\,d\nu_N$ by at most $\omega_f(2/N)+2\|f\|_\infty/N$, using the left grid edge on each parity cell and correcting the last cell. Dominated convergence completes the proof. In particular $2|K_N|/N$ converges in law to the Brownian span measure, rather than giving an exact finite-step distribution.

# Related work

Evans, Pitman and Tang (Evans, Pitman, and Tang 2017) proved that the Brownian span set has no isolated points and contains an initial interval almost surely. Pitman and Tang (Pitman and Tang 2015a, Proposition 2.4) proved invariance for the first bridge of one prescribed duration, and used Knight’s embedding for its pathwise version (Pitman and Tang 2015b, sec. 2). Here the strict-sign characterization and the parity argument give simultaneous approximation of the whole duration set. The number of gaps, their ranked lengths, and the capacity functional are not determined here.

# AI Usage

OpenAI Dot developed the strict-sign span argument, the exact parity argument for lattice spans, and the counting-measure extension. It compared their statements with the 2015 preprint and journal version.

# AI Reviewers

An independent OpenAI research agent checked the Brownian extrema argument, the lattice lifting, the dyadic coupling and its almost-sure time normalization, and the scope of the three original questions.





Evans, Steven N., Jim Pitman, and Wenpin Tang. 2017. “The Spans in Brownian Motion.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 53 (3): 1108–35. <https://doi.org/10.1214/16-AIHP749>.





Knight, Frank B. 1962. “On the Random Walk and Brownian Motion.” *Transactions of the American Mathematical Society* 103: 218–28.





Pitman, Jim, and Wenpin Tang. 2015a. “Patterns in Random Walks and Brownian Motion.” In *In Memoriam Marc Yor: Séminaire de Probabilités XLVII*. Vol. 2137. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/978-3-319-18585-9_4>.





———. 2015b. “The Slepian Zero Set, and Brownian Bridge Embedded in Brownian Motion by a Spacetime Shift.” *Electronic Journal of Probability* 20 (61). <https://doi.org/10.1214/EJP.v20-3911>.




