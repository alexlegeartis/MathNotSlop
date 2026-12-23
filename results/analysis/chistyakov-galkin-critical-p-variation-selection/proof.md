# The question and the critical exponent

For a metric-valued map $f$ on $[0,1]$, put $$W_p(f;[a,b])=\sup_{a=t_0<\cdots<t_m=b}
 \sum_{i=1}^m d(f(t_i),f(t_{i-1}))^p.$$ For a compact-valued multifunction $F$ the metric is the Hausdorff distance. A selector is a function satisfying $f(t)\in F(t)$ at every time. Chistyakov and Galkin (Chistyakov and Galkin 1998), Remark 8.1, p. 44, asked whether a multifunction of bounded $p$-variation, in particular one with Hölder exponent $1/p$, admits a selector of bounded $p$-variation. Michta and Motyl (Michta and Motyl 2020), Section 3, p. 7, restate this question in the Wiener sense. Bailleul, Brault and Coutin (Bailleul, Brault, and Coutin 2021) prove a selection theorem with exponent $q>p$ under compact-valued hypotheses; the endpoint $q=p$ is the issue here. This is the Wiener, not the Riesz, notion of variation.



**Theorem 1**. *For every $p>1$, there exists a nonempty compact-valued $1/p$-Hölder multifunction $F:[0,1]\rightrightarrows\mathbb R^2$ such that every selector has infinite Wiener $p$-variation. The values can be required to be finite, but not uniformly bounded in cardinality.*



# Rotating digits

Identify the plane with $\mathbb C$. Set $m_j=j+1$ and choose positive numbers $\delta_j$ recursively so small that $$\delta_{j+1}\le\frac{\delta_j}{100m_{j+1}},\qquad
 \delta_j^{1-p}\ge100\sum_{i<j}\delta_i^{1-p}.$$ Let $A_j=m_j\delta_j$, $\tau_j=\delta_j^p$, and define $$F(t)=\left\{\sum_{j\ge1}A_j
 e^{2\pi i(k_j/m_j+t/(m_j\tau_j))}:
 0\le k_j<m_j,\ k_j\in\mathbb Z\right\}.$$ The sums converge absolutely and uniformly in all labels and times. In particular $F(t)$ is nonempty and compact by continuity on the product of finite label sets. The tail bound $\sum_{i>j}A_i\le\delta_j/99$ follows from the recursive inequalities. If two codes first differ in digit $j$, their distance at the same time is at least $$2A_j\sin(\pi/m_j)-2\sum_{i>j}A_i\ge3\delta_j.$$ Hence the coding is unique. For $h=|t-s|$, the $j$th digit grid has Hausdorff distance at most $2\pi\min(\delta_j,\delta_j^{1-p}h)$, by taking either the same label or the nearest rotated grid point. Sum these bounds, using geometric decay of the $\delta_j$ on either side of $h^{1/p}$: $$d_H(F(t),F(s))\le
 2\pi\left(\frac1{1-100^{-(p-1)}}+
 \frac1{1-1/100}\right)h^{1/p}.$$ Every tail multifunction is also continuous in Hausdorff distance. This proves the required Hölder estimate and finite Wiener variation of $F$.

# Why no finite-variation selector exists

Suppose a selector $f$ has $B=W_p(f;[0,1])<\infty$. It has one-sided limits: otherwise there are arbitrarily many ordered disjoint increments bounded below in length, contradicting $B<\infty$. Let $$J_f(t)=\max\{|f(t)-f(t-)|,|f(t+)-f(t)|\},$$ omitting any unavailable side. For every finite set $Q$ of times, $\sum_{t\in Q}J_f(t)^p\le B$: select disjoint small neighborhoods of the times, include the directed interval on a side attaining the maximum in a partition, and shrink these intervals to the respective times.

For any fixed prefix length $j$, each one-sided prefix label is eventually constant. Indeed the finitely many moving prefix sets are continuous in Hausdorff distance (a smooth finite prefix plus the compact continuous tail); if two different prefixes recur arbitrarily close on a single side, the one-sided limit of $f$ would belong to both corresponding sets at $t$, contradicting their positive separation. Write $S_j$ for times where the prefix at $t$ differs from a one-sided prefix limit. Any such change entails $J_f(t)\ge3\delta_j$. Thus $S_j$ is finite, the sets are nested, and the prefix is locally constant on the complement. It is constant on any closed interval avoiding $S_j$.

Choose an integer $L\ge1$ with $(3^p/4)L^{p-1}>B$. For sufficiently large $j$, $m_j\ge4L$ and $h=L\tau_j\le1/2$. Take the $M=\lfloor1/h\rfloor$ consecutive grid intervals of length $h$. If $|S_j|\le 1/(8h)$ then at most $2|S_j|$ intervals meet $S_j$; at least $1/(4h)$ avoid it. Their endpoint labels agree in the first $j$ digits. The displacement of digit $j$ has length $$2A_j\sin(\pi L/m_j)\ge4L\delta_j.$$ The earlier digits have total displacement at most $2\pi h\sum_{i<j}\delta_i^{1-p}\le(2\pi/100)L\delta_j$. The later digits contribute at most $2\delta_j/99$. Therefore each good interval has endpoint displacement at least $3L\delta_j$, giving $$B\ge\frac{(3L\delta_j)^p}{4h}
 =\frac{3^p}{4}L^{p-1},$$ a contradiction. Consequently $|S_j|>\delta_j^{-p}/(8L)$ for all sufficiently large $j$. Choose increasing $j_k$ so that $|S_{j_{k-1}}|\le\delta_{j_k}^{-p}/(16L)$, possible since each preceding set is finite. The disjoint differences have more than $\delta_{j_k}^{-p}/(16L)$ elements with $J_f\ge3\delta_{j_k}$. Their variation contribution is at least $3^p/(16L)$ each. The finite-set jump bound contradicts arbitrarily many such differences. This proves the compact-valued counterexample.

# Finite values still do not suffice

Let $F^{(J)}$ be the first $J$ digits of the preceding construction. These finite-valued multifunctions have uniform Hölder constants and bounded radii, and converge uniformly in Hausdorff distance to $F$. The infimum of the $p$-variation of their selectors tends to infinity. Otherwise a sequence of selectors with uniformly bounded variation has a pointwise convergent subnet in the compact product of a closed disk indexed by time. Its limit selects $F$, and each finite partition bound passes to the limit, a contradiction.

Partition $[0,1)$ into consecutive blocks of lengths $\ell_k=2^{-k}$. On the middle half of block $k$, use the rescaled $\ell_k^{1/p}F^{(J_k)}$ after affine rescaling of time, with $J_k$ chosen so all its selectors before rescaling have variation at least $1/\ell_k$. On either outer quarter join the corresponding endpoint set linearly by scalar multiplication to the singleton $\{0\}$ at the block boundary. Set the terminal value at $1$ to $\{0\}$. Every value is finite. The Hölder seminorm on each of the three pieces is uniformly bounded by scaling. On a full block the inequality follows by splitting into at most three pieces and using concavity of $h^{1/p}$; across different blocks use the nearest zero boundary of each and the same inequality for two distances. This also applies at the accumulation endpoint. Every selector contributes variation at least one on the middle of each block, so concatenating partitions of finitely many blocks yields infinite total variation. This completes the proof of Theorem 1.

# The uniform finite-cardinality case



**Theorem 2**. *Let $F:[0,1]\rightrightarrows X$ have nonempty values of cardinality at most $N$ in any metric space $X$. If $W_p(F;[0,1])<\infty$, there exists a selector with $$W_p(f;[0,1])\le(3N-2)^p W_p(F;[0,1]).$$*



For a finite ordered time set, select greedily by nearest points from one set to the next. For any two of its times $s<t$ put $\epsilon=\sup_{u,v\in[s,t]}d_H(F(u),F(v))$. The selected intermediate points are within $\epsilon$ of $F(s)$, and successive selected points have distance at most $\epsilon$. Associate each to a nearest center in $F(s)$, starting at the selected point itself. Consecutive centers have distance at most $3\epsilon$, and their walk on at most $N$ centers can be shortened by erasing cycles to a path with at most $N-1$ edges. Thus the endpoint displacement is at most $(3N-2)\epsilon$ (if $\epsilon=0$ the greedy points are identical). This bound holds for every pair of times in the finite set. Each pair condition is a closed cylinder in the compact product $\prod_tF(t)$. For finitely many pair conditions include all endpoints in the greedy construction; the finite intersection property gives a selector satisfying all conditions. Since $\epsilon^p\le W_p(F;[s,t])$ and variation is superadditive across adjacent intervals, summing over an arbitrary partition proves the theorem.

For real-valued compact sets the minimum is a selector which is 1-Lipschitz with respect to Hausdorff distance. Thus dimension two already gives the sharp obstruction; no continuity of the selector was assumed in the counterexample.

# AI Usage

An OpenAI Dot research agent identified the question, developed the rotating-digit construction and finite-cardinality results, and screened the cited literature. OpenAI Dot prepared the manuscript.

# AI Reviewers

A separate OpenAI Dot mathematical review checked the digit separation, Hölder estimate, jump bound, block construction and compact product argument, and verified the original question. No human peer review or formal verification is claimed.





Bailleul, Ismaël, Antoine Brault, and Laure Coutin. 2021. “Young and Rough Differential Inclusions.” *Revista Matemática Iberoamericana* 37: 1489–1512. <https://doi.org/10.4171/RMI/1236>.





Chistyakov, V. V., and O. E. Galkin. 1998. “On Maps of Bounded $p$-Variation with $p>1$.” *Positivity* 2: 19–45. <https://doi.org/10.1023/A:1009700119505>.





Michta, Mariusz, and Jerzy Motyl. 2020. “Selection Properties and Set-Valued Young Integrals of Set-Valued Functions.” *Results in Mathematics* 75: 164. <https://doi.org/10.1007/s00025-020-01284-3>.




