# Growth of Merges of Permutation Classes (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

The exponential growth rate of the merge of two permutation classes with growth rates $a$ and $b$ is $(\sqrt a+\sqrt b)^2$. More generally, if at least one class is proper and at least one is infinite, forgetting the colors in the colored-merge convolution loses only a subexponential factor. The proof uses the Marcus–Tardos linear bound for occupied grid cells to separate two large families of input permutations by a small displacement, while retaining almost all of the entropy of their two interleavings. This answers Question 4 of Albert, Pantone and Vatter (2016), including their specific Question 10, without sum or skew closure or a finite-intersection hypothesis.

## Original question

A permutation class is a downset for pattern containment. We use nonempty classes, containing the empty permutation. The merge $\mathcal C\odot\mathcal D$ consists of the permutations whose entries can be colored red and blue so that the respective subpermutations belong to $\mathcal C$ and $\mathcal D$. Write $c_r=|\mathcal C_r|$ and $d_s=|\mathcal D_s|$. The growth rate $\operatorname{gr}(\mathcal C)$ is the limit of $c_r^{1/r}$, when it exists. In particular, a proper class omits a nonempty pattern; this is different from the expression *proper growth rate*, which means that the limit exists.

[Albert, Pantone and Vatter (2019)](https://doi.org/10.1216/RMJ-2019-49-2-355) ask in [Question 4, p. 4 of arXiv v1 (2016)](https://arxiv.org/pdf/1608.06969v1#page=4):
> Is it the case that
> $$
> \operatorname{gr}(\mathcal C\odot\mathcal D)=
> \bigl(\sqrt{\operatorname{gr}(\mathcal C)}
> +\sqrt{\operatorname{gr}(\mathcal D)}\bigr)^2
> $$
> for every pair of classes $\mathcal C$ and $\mathcal D$ with proper growth rates?

Their [Question 10, p. 8](https://arxiv.org/pdf/1608.06969v1#page=8) asks:

> Is $\operatorname{gr}(\operatorname{Grid}(\operatorname{Av}(21)\ \operatorname{Av}(21))\odot\operatorname{Av}(21))=3+2\sqrt2$?

Both are also listed on [Pantone's publication page](https://www.jaypantone.com/publications/013-staircases/). We first prove a sequence-level statement that does not require the two rates to exist.

**Theorem 1.**
Let $\mathcal C,\mathcal D$ be nonempty permutation classes, at least one of them proper and at least one infinite. Set
$$
 M_n=|(\mathcal C\odot\mathcal D)_n|,
 \qquad A_n=\sum_{r=0}^n\binom nr^2c_r d_{n-r}.
$$
Then $\log M_n=\log A_n+o(n)$ as $n\to\infty$.

The assumption that one class is proper is natural: for two classes of all permutations, $M_n=n!$ but $A_n=2^n n!$.

## A finite separation argument

For $r+s=n$, a colored merged permutation is uniquely specified by $\sigma\in\mathcal C_r$, $\tau\in\mathcal D_s$, and two words $X,Y$ of length $n$ with $r$ red letters and $s$ blue letters. The words prescribe the colors of the positions, respectively the values in increasing order. The selected values of each color are assigned to its selected positions according to the given input permutation. This is a bijection, so $A_n$ counts colored merges and $M_n\leq A_n$. The colored convolution and upper bound are classical [Albert (2007)](https://arxiv.org/pdf/math/0505485v2#page=9), [Claesson–Jelínek–Steingrímsson (2012)](https://doi.org/10.1016/j.jcta.2012.05.006), [Albert–Pantone–Vatter (2019)](https://doi.org/10.1216/RMJ-2019-49-2-355), [Albert et al. (2026)](https://arxiv.org/pdf/2202.07715v3#page=18).

By symmetry, let $\mathcal C$ omit a fixed pattern $\rho$. Write
$$
 H(t)=-t\log t-(1-t)\log(1-t),\qquad H(0)=H(1)=0.
$$
We show that for fixed $0<\eta<1/2$ and $0<\varepsilon<1/20$, uniformly when $p=r/n$, $q=s/n$ are at least $\eta$ and $c_r d_s>0$,
$$
M_n\ge c_r d_s
 \exp\bigl(2(1-2\varepsilon)nH(p)-nH(6\varepsilon)-o(n)\bigr).\tag{1}
$$

### Sparse masks and a common shift

Represent a red input $\sigma$ by its normalized plot
$$
 P(\sigma)=\{(j/r,\sigma(j)/r):1\le j\le r\}.
$$
Partition $(0,1]$ into $m$ equal half-open intervals on each axis. The $m$ by $m$ occupancy matrix avoids the permutation matrix of $\rho$: an occurrence in distinct rows and columns would supply plot points in the strict coordinate orders of $\rho$. Thus the linear matrix bound of Marcus and Tardos [Marcus–Tardos (2004), Theorem 1](https://web.math.princeton.edu/~amarcus/papers/permmat/MarcusTardos_permmat.pdf#page=2) implies that at most $K_\rho m$ cells are occupied, for a constant $K_\rho$ depending only on $\rho$.

The closed union $S$ of the occupied cells is one of at most $2^{m^2}$ masks. Fix a mask shared by a family $\mathcal C'_r$ of size at least $2^{-m^2}c_r$. For $h\ge0$ put
$$
 S^{(h)}=\{z\in\mathbb R^2:\operatorname{dist}_\infty(z,S)\le h\}.
$$
Each expanded occupied cell has side $5/m$ when $h=2/m$, so
$$
\operatorname{Leb}_2(S^{(2/m)})\le 25K_\rho/m .\tag{2}
$$

Take a uniform random displacement $a=(a_x,a_y)$ from $[-c\varepsilon,c\varepsilon]^2$, where $c=\eta/4$. For any fixed normalized blue plot point $z$, area scaling gives
$$
 \Pr(z+a/q\in S^{(2/m)})
 \le \frac{q^2\operatorname{Leb}_2(S^{(2/m)})}{4c^2\varepsilon^2}
 \le \frac{25K_\rho}{4c^2\varepsilon^2m}.
$$
Choose $m$ so large, but fixed independently of $n,r,s$, that this is at most $\varepsilon/2$. Averaging over the points of all $\tau\in\mathcal D_s$ gives a single displacement $a$ for which the mean fraction of points $z$ with $z+a/q\in S^{(2/m)}$ is at most $\varepsilon/2$. By Markov's inequality at least half the blue permutations have at most $\varepsilon s$ such points. Call this family $\mathcal D'_s$. The mask and displacement, which may depend on $n,r$, are now fixed for all selected inputs and interleavings.

### Realizing the shift without losing leading entropy

Consider one of the two coordinates and write $a_0=a_x$ or $a_y$. Set
$$
 L=\lfloor\varepsilon n\rfloor,\quad U=\lfloor(1-\varepsilon)n\rfloor,
 \quad N=U-L.
$$
Prescribe cumulative red counts at the two endpoints,
$$
 R_L=\lfloor r(L/n+a_0)\rfloor,\qquad
 R_U=\lfloor r(U/n+a_0)\rfloor.
$$
These prescriptions are feasible for sufficiently large $n$, uniformly in $p,q,a_0$: both colors have a positive linear margin in each boundary block, because $|ra_0|\le \min(p,q)\varepsilon n/4$. The central red count is $B=R_U-R_L=pN+O(1)$. Fix any boundary words with the prescribed counts.

Among the $\binom NB$ possible central words, a fraction $1-o(1)$ have all prefix counts satisfying
$$
\left|R(j)-R_L-\frac{B(j-L)}N\right|\le 3n^{3/4},
 \qquad L\le j\le U .\tag{3}
$$
Indeed, for a uniform $B$-subset of the $N$ positions, the variance of the count in each prefix is at most $N$, since the individual indicators have nonpositive covariances. At mesh points spaced by at most $\lceil n^{3/4}\rceil$, Chebyshev's inequality gives failure probability at most $n^{-1/2}$ for deviation above $n^{3/4}$. There are $O(n^{1/4})$ mesh points. Both the actual count and its mean increase by at most the mesh length between adjacent mesh points; the union bound therefore proves (3).

Call the resulting family of words $\mathcal W(a_0)$. Endpoint rounding in (3) yields, uniformly on the central block,
$$
\begin{aligned}
 R(j)/r&=j/n+a_0+O_\eta(n^{-1/4}),\\
 (j-R(j))/s&=j/n-(p/q)a_0+O_\eta(n^{-1/4}).
\end{aligned}\tag{4–5}
$$
Stirling's formula, using $B=pN+O(1)$ and $p,q\ge\eta$, gives
$$
\log|\mathcal W(a_0)|=(1-2\varepsilon)nH(p)+o(n).\tag{6}
$$
The error is uniform, since the mesh estimate and the margin at both endpoints are uniform.

### Forgetting the colors

Choose $\sigma\in\mathcal C'_r$, $\tau\in\mathcal D'_s$, $X\in\mathcal W(a_x)$ and $Y\in\mathcal W(a_y)$. We obtain at least
$$
2^{-m^2-1} c_r d_s\exp\bigl(2(1-2\varepsilon)nH(p)-o(n)\bigr)\tag{7}
$$
distinct colored permutations. In a merged permutation $\pi$, let $w=(i/n,\pi(i)/n)$ be one of its normalized points. If both coordinates lie in $[L/n,U/n]$, the corresponding red input point $z$ satisfies
$$
 w+a=z+O_\eta(n^{-1/4})
$$
by (4) in each coordinate. For a blue point (5) gives instead
$$
 w+a=z+a/q+O_\eta(n^{-1/4}),
$$
since $1+p/q=1/q$. Each error estimate is in the sup norm.

For a fixed underlying $\pi$, define a deterministic coloring: declare $w$ red precisely when $w+a\in S^{(1/m)}$. When $n$ is sufficiently large, central red points are all classified correctly. Any central blue point incorrectly classified red has $z+a/q\in S^{(2/m)}$; there are at most $\varepsilon s$ of them. There are at most $4\varepsilon n+O(1)$ points outside the central square, since both coordinates of the plot are uniform grids. Thus every selected coloring of $\pi$ differs from this deterministic coloring in at most $6\varepsilon n$ positions for large $n$.

The mask and displacement were fixed before making any of the selections. Consequently each underlying $\pi$ occurs with at most
$$
 \sum_{j=0}^{\lfloor6\varepsilon n\rfloor}\binom nj
 \le \exp\bigl(nH(6\varepsilon)+o(n)\bigr)
$$
of the selected colorings, whether or not its deterministic coloring is itself valid. Dividing (7) by this upper bound proves (1); the factor $2^{-m^2-1}$ is independent of $n$. Notice that we have not bounded the number of *all* valid colorings of a permutation, only those in the selected high-entropy family.

## The convolution asymptotic

**Proof of Theorem 1.**
An infinite permutation class contains a permutation of every length, so $A_n,M_n>0$. Choose $r_n$ maximizing the summand of $A_n$, set $s_n=n-r_n$ and $p_n=r_n/n$. Then
$$
 A_n\le(n+1)\binom n{r_n}^2 c_{r_n}d_{s_n}.
$$
Suppose the normalized logarithmic loss $(\log A_n-\log M_n)/n$ is bounded below by a positive constant on a subsequence. Pass to a further subsequence where $p_n\to p_*$.

If $p_*=0$ or $1$, the fixed-cut direct sum injects all $c_{r_n}d_{s_n}$ pairs into the merge. Therefore the loss is at most
$$
 \log(n+1)+2\log\binom n{r_n}
 \le \log(n+1)+2nH(p_n)=o(n),
$$
a contradiction. This includes an empty input permutation.

Otherwise choose $\eta>0$ with $p_n,1-p_n\ge\eta$ eventually. For each fixed $\varepsilon$ as above, (1) and the same binomial entropy bound imply
$$
 0\le \limsup\frac{\log A_n-\log M_n}{n}
 \le 4\varepsilon H(p_*)+H(6\varepsilon)
$$
along this subsequence. Here $\eta,\varepsilon$, hence $m$, are fixed before taking the limit in $n$. Now let $\varepsilon\downarrow0$, again a contradiction.
$\square$

## Growth rates

**Corollary 2.**
If the nonempty permutation classes $\mathcal C,\mathcal D$ have finite growth rates $a,b$, then
$$
 \operatorname{gr}(\mathcal C\odot\mathcal D)
 =(\sqrt a+\sqrt b)^2 .
$$

**Proof.**
For $\delta>0$ there are constants $K_\delta,K'_\delta$ with $c_r\le K_\delta(a+\delta)^r$ and $d_s\le K'_\delta(b+\delta)^s$ for all sizes. The classical upper bound follows from
$$
 \begin{aligned}
 A_n &\le K_\delta K'_\delta
  \left(\sum_{r=0}^n\binom nr
   (a+\delta)^{r/2}(b+\delta)^{(n-r)/2}\right)^2\\
 &=K_\delta K'_\delta(\sqrt{a+\delta}+\sqrt{b+\delta})^{2n}.
 \end{aligned}
$$
If $a,b>0$, put $p=\sqrt a/(\sqrt a+\sqrt b)$ and take the summand $r=\lfloor pn\rfloor$. The existence of the input growth rates and Stirling's formula imply
$$
 \liminf \frac{\log A_n}{n}
 \ge 2H(p)+p\log a+(1-p)\log b=2\log(\sqrt a+\sqrt b).
$$
Since finite-rate classes are proper, Theorem 1 and $\delta\downarrow0$ give the claimed limit.

A class with rate zero is finite, since an infinite class has at least one permutation of every length. If $a=0$, the merge contains $\mathcal D$ and the upper bound above tends to $b$; similarly for $b=0$. Both finite classes give a finite merge.
$\square$

If an extended rate $+\infty$ is allowed, Marcus–Tardos implies that the corresponding class is the class of all permutations, whose merge with any nonempty class is again the class of all permutations. If one also allows the genuinely empty family as a class, its merge is empty by definition; this is the degenerate exception to the literal equality with a nonempty partner of positive growth rate, distinct from a class containing only the empty permutation.

For Question 10, let $\mathcal C$ be the juxtaposition of two increasing classes. Choosing the left set of values gives $2^r$ representations at length $r$, and each permutation has at most $r+1$ possible cuts. Hence $2^r/(r+1)\le c_r\le 2^r$, so its growth rate is $2$. The increasing class has growth rate $1$. Corollary 2 gives $3+2\sqrt2$ as requested. The six-pattern basis of this merge was already identified in [Albert–Pantone–Vatter (2019), p. 8 of arXiv v1](https://doi.org/10.1216/RMJ-2019-49-2-355).

## Related Work

The upper bound is due to [Albert (2007)](https://arxiv.org/pdf/math/0505485v2#page=9) and [Claesson, Jelínek and Steingrímsson (2012)](https://doi.org/10.1016/j.jcta.2012.05.006). [Albert's finite-intersection proof (2007), pp. 9–10 of the preprint](https://arxiv.org/pdf/math/0505485v2#page=9) already uses Hamming ambiguity of colorings; if the classes have finite intersection of maximum length $k$, any two valid colorings differ in at most $2k$ positions. [Albert et al. (2010), Theorem 4](https://www.rbrignall.org.uk/papers/321avoiders.pdf#page=5) also established the upper bound and a different exact formula, $\max(\operatorname{gr}(\mathcal C),\operatorname{gr}(\mathcal D))$, for merges with a bounded number of color changes in position and value. [Albert, Pantone and Vatter (2019), Theorem 3](https://doi.org/10.1216/RMJ-2019-49-2-355) obtained equality in the unrestricted upper bound when each class is sum closed or skew closed; in particular this covers principal classes. [Vatter's updated survey, Section 12.3.1](https://vincevatter.com/math/permutation-classes/) discusses these sufficient conditions and the general question.

The colored convolution is also the counting function in Example 3.4 of [Albert et al. (2026)](https://arxiv.org/pdf/2202.07715v3#page=18); the same work, in Section 2.4, gives a two-catalytic-variable specification for the six-pattern class of Question 10 and numerical evidence in favor of the conjecture. The additional step here is to obtain a sufficiently large family of interleavings whose colors are nearly determined by the uncolored plot, using sparse masks and a displacement, without any closure or finite-intersection assumption.

Recent work further develops upper bounds for blockable patterns using the classical merge inequality [Sethi–Wei (2025), Lemma 1.7](https://arxiv.org/pdf/2512.22580v1#page=4), strict inequalities between Stanley–Wilf limits of particular principal classes [Bóna (2026)](https://arxiv.org/abs/2611.38547v2), and pressures for weighted pattern-avoiding matrices [Rastegar (2026)](https://arxiv.org/abs/2612.41305). These concern different decompositions or weighted enumeration rather than equality of the general uncolored merge convolution. [Pantone and Vatter (2026)](https://arxiv.org/abs/2610.30369) show that a proper permutation class need not have a growth rate. Theorem 1 requires no convergence of either input speed; Corollary 2 assumes the two input rates exist and does not assert such existence in general.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
Two independent OpenAI Dot reviewers checked the original question, the mathematical arguments, the relevant prior work and the stated scope. The second review was blinded to the first verdict.
