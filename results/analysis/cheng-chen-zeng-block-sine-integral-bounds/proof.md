# Block sine-integral bounds with mean value bounded variation (2016)

Alexey Kravatskiy  
Research led by OpenAI Dot  
December 29, 2026

## Abstract
A nonnegative function, smooth on $(0,\infty)$ and vanishing for $x\ge1$, can satisfy $xf(x)\le 1$ and the mean value bounded variation condition at infinity while its first sine-integral block is unbounded in the frequency. This refutes the equivalence posed by Cheng, Chen and Zeng in 2016, even when every individual block integral exists. For every admissible partition, we prove the exact equivalence between uniform boundedness of the absolute block sum away from zero and boundedness of $xf(x)$ at infinity. The full sum requires an additional first-block condition; an all-scale variation hypothesis restores the global equivalence.

## Original question
Cheng, Chen and Zeng [1], Definition 2, consider functions $f:[0,\infty)\to[0,\infty)$ that are absolutely continuous on compact subintervals of $(0,\infty)$ and satisfy, for some $\lambda\ge2$ and $K>0$,
$$
\int_r^{2r}|f'(x)|\,dx
 \le \frac K r\int_{r/\lambda}^{\lambda r} f(x)\,dx
 \quad\text{for all sufficiently large }r.\tag{1}
$$
The paper calls this mean value bounded variation (MVBVF). Fix a sequence $a_0=0$, $a_1=1<a_2<\cdots$ with
$$
\sum_{j=i}^\infty \frac1{a_j}\le \frac A{a_i}
 \quad(i\ge1)\tag{2}
$$
for some finite $A$. In particular $a_j\to\infty$.
Remark 1 poses the following equivalence under these hypotheses:
> $$
>  \sum_{i=0}^\infty
>  \left|\int_{a_i}^{a_{i+1}} f(x)\sin(xy)\,dx\right|=O(1)
> $$
> “holds if and only if $xf(x)=O(1)$.”
>
> — Cheng, Chen and Zeng, Theorem 16, p. 371 [1]
The left side is intended uniformly for $y\ge0$, as is clear from their Theorem 11 and its proof. We denote its supremum by $B(f,a)$, requiring the first integral to exist for each frequency. The counterexample below even satisfies the global pointwise bound on $xf(x)$, so it refutes the proposed equivalence whether its right side is interpreted globally or at infinity.


## Counterexamples at zero
Choose $\phi\in C_c^\infty((1/2,1))$ with $0\le\phi\le1$ and $\phi\not\equiv0$, and put $g(t)=\phi(\sin t)\sin t$. This smooth nonnegative periodic function has positive integral over a period. Comparing its integral on consecutive periods with a harmonic series gives
$$
\int_2^T g(t)\frac{dt}{t}\longrightarrow\infty.\tag{3}
$$
Construct intervals $[1/y_j,b_j]\subset(0,1)$ inductively. Take $b_1=1/2$ and, for $j>1$, take
$$
 0<b_j<\min(2^{-j},1/(2y_{j-1})).
$$
Write $P_{j-1}=\sum_{i<j}\int_0^1 f_i(x)\,dx$, where the earlier functions are smooth and compactly supported away from zero. By (3) we can choose $y_j>4/b_j$, larger than the preceding $y_{j-1}$ if any, with
$$
 \int_2^{y_j b_j/2}g(t)\frac{dt}{t}>P_{j-1}+j+2.
$$
Let $\chi_j$ be a smooth cutoff supported in $(1/y_j,b_j)$, taking values in $[0,1]$ and equal to one on $[2/y_j,b_j/2]$. Define
$$
 f_j(x)=\frac{\chi_j(x)\phi(\sin(y_jx))}{x},
 \qquad f(x)=\sum_{j\ge1}f_j(x)\quad(x>0),\qquad f(0)=0.
$$
The supports are disjoint and locally finite away from zero. Hence $f\in C^\infty(0,\infty)$, $0\le xf(x)\le1$, and $f$ vanishes for $x\ge1$. Condition (1) holds for $r\ge1$. Each individual first-block integral is absolutely convergent, because $|f(x)\sin(xy)|\le y$ for $0<x<1$.

At frequency $y_j$, the contribution from the $j$th band is nonnegative and exceeds $P_{j-1}+j+2$, by substituting $t=y_jx$ in its central interval. The absolute contribution of all earlier bands is at most $P_{j-1}$, while all later bands lie in $(0,1/y_j)$ and together contribute in absolute value at most
$$
 \int_0^{1/y_j} y_j x f(x)\,dx\le1.
$$
Therefore $\int_0^1f(x)\sin(y_jx)\,dx>j+1$. This tends to infinity. Every admissible sequence starts with $[0,1]$, so $B(f,a)=\infty$ for all such sequences, including $a_i=2^{i-1}$ ($i\ge1$), for which $A=2$.

This also contradicts the sufficient condition in Theorem 11 of [1], which assumes a global bound on $xf(x)$. In its proof (p. 363), the dyadic variation estimate is used at scales starting from $1/y$; these scales need not be sufficiently large to satisfy Definition 2.

If the proposed right side means a global bound, the converse also fails. Choose a nonnegative $\psi\in C_c^\infty((-1,1))$ with $\psi(0)=1$. Set
$$
 r_j=2^{-j},\quad w_j=2^{-4j},\qquad
 \widetilde f(x)=\sum_{j\ge2}2^{2j}\psi((x-r_j)/w_j),
 \quad \widetilde f(0)=0.
$$
The supports are disjoint in $(0,1)$. Again (1) holds at infinity, and $\widetilde f$ is smooth on $(0,\infty)$. Its $L^1(0,1)$ norm is finite, since $\sum_{j\ge2}2^{2j}w_j<\infty$. Thus $B(\widetilde f,a)<\infty$, but $r_j\widetilde f(r_j)=2^j\to\infty$.


## The corrected criterion
**Theorem.**
Assume (1) and (2), with the hypotheses of Section 1. Then
$$
\sup_{y\ge0}\sum_{i=1}^\infty
 \left|\int_{a_i}^{a_{i+1}} f(x)\sin(xy)\,dx\right|<\infty
 \quad\Longleftrightarrow\quad
 xf(x)=O(1)\quad(x\to\infty).\tag{4}
$$
Consequently $B(f,a)<\infty$ if and only if $xf(x)$ is bounded at infinity and the first-block sine integral exists for every $y\ge0$ and is bounded uniformly in $y$. In particular, if $f\in L^1(0,1)$, the bound at infinity alone is necessary and sufficient.

If (1) holds for every $r>0$ with the same constants instead, then $B(f,a)<\infty$ is equivalent to $\sup_{x>0}xf(x)<\infty$.


**Proof.**
*Necessity at infinity.*
Let the left side of (4) be bounded by $M$. The triangle inequality gives
$$
 \left|\int_1^{a_{n+1}}f(x)\sin(xy)\,dx\right|\le M
 \quad(n\ge1,\ y\ge0).
$$
Integrate against $e^{-Ry}\,dy$ for $R>0$. Fubini's theorem applies on the finite interval $[1,a_{n+1}]$. Since
$$
 \int_0^\infty e^{-Ry}\sin(xy)\,dy=\frac{x}{R^2+x^2},
$$
nonnegativity and monotone convergence give
$$
 0\le\int_1^\infty f(x)\frac{x}{R^2+x^2}\,dx\le\frac{M}{R}.
$$
The kernel is at least $\lambda/((1+\lambda^2)R)$ on $[R/\lambda,\lambda R]$. Thus for $R\ge\lambda$,
$$
\int_{R/\lambda}^{\lambda R}f(x)\,dx
 \le \frac{1+\lambda^2}{\lambda}M.\tag{5}
$$
For $x\in[R,2R]$, absolute continuity yields $f(R)\le f(x)+\int_R^{2R}|f'|$. Averaging over that interval and using (1) at sufficiently large $R$ yields
$$
 Rf(R)\le (1+K)\int_{R/\lambda}^{\lambda R}f
 \le (1+K)\frac{1+\lambda^2}{\lambda}M.
$$

*Sufficiency at infinity.*
If $xf(x)$ is bounded at infinity, local continuity gives $f(x)\le C_0/x$ for all $x\ge1$. From (1), for sufficiently large $r$,
$$
 \int_r^{2r}|f'|\le 2 KC_0(\log\lambda)/r.
$$
Summing along $2^jr$ and absorbing finite initial variation gives $\int_r^\infty|f'|\le C_1/r$ for all $r\ge1$, for a finite constant $C_1$. Integration by parts now bounds every interval $1\le u<v$ and $y>0$ by
$$
\left|\int_u^v f(x)\sin(xy)\,dx\right|
 \le\frac{f(u)+f(v)+\int_u^v|f'|}{y}
 \le\frac{D}{yu},\qquad D=2C_0+C_1.\tag{6}
$$
Put $Y=1/y$. If $Y<1$, summing (6) for all blocks with $i\ge1$ gives at most $DA/y\le DA$ by (2). If $Y\ge1$, choose $k\ge1$ with $a_k\le Y<a_{k+1}$. The portions of blocks in $[1,Y]$ have combined absolute integral at most $y\int_1^Y xf(x)\,dx\le C_0$. The portion $[Y,a_{k+1}]$ is bounded by $D/(yY)=D$, and all subsequent complete blocks have sum at most $DA/(ya_{k+1})\le DA$. Splitting a block can only increase the sum of absolute values. At $y=0$ every integral vanishes.

This proves (4). The first-block condition follows because the full sum is the sum in (4) plus one nonnegative term. If $f\in L^1(0,1)$, that term is at most $\|f\|_{L^1(0,1)}$.

*All scales.*
Assume now that (1) holds for every $r>0$. If $B(f,a)<\infty$, the integral at $y=1$ over $[0,1]$ converges. Nonnegativity and $\sin x\ge x\sin1$ there imply $\int_0^1xf(x)\,dx<\infty$. Apply the preceding Laplace argument with lower endpoint zero, using boundedness of the truncated integrals from 0 to $a_{n+1}$. Fubini near zero follows from
$$
 |\sin(xy)|\le xy,\qquad
 \int_0^\infty y e^{-Ry}\,dy=R^{-2}.
$$
Now (5) holds for every $R>0$, and (1) bounds $Rf(R)$ for every $R>0$.

Conversely, a global bound on $xf(x)$ gives the same dyadic variation estimate and (6) for every $u>0$. For $Y=1/y>0$, the parts of blocks in $[0,Y]$ contribute at most $C_0$ in total, the crossing remainder at most $D$, and the subsequent blocks at most $DA$. Here the crossing block may be $[a_0,a_1]=[0,1]$, and all subsequent block starting points are positive. Absolute convergence at zero follows from the global bound on $xf(x)$. This proves the final assertion.
$\square$


## Related Work
Feng and Zhou [2] studied the corresponding discrete inequality. Zhao [3], Corollary 1 (p. 910), already characterizes bounded ungrouped sine-integral tails, uniformly over sufficiently large cutoffs and all frequencies. His Lemma 3 (p. 905) contains the variation-to-pointwise-bound estimate used above, and his Definition 3 (p. 912) explicitly introduces all-scale mean value bounded variation. His Theorem 6 treats the ungrouped full sine integral with an additional uniform unit-window integrability hypothesis. The absolute block sum and its first-block obstruction are distinct from these results. The necessity proof here uses bounded transforms at a single sequence of endpoints through the positive Laplace kernel.

The low/high-frequency splitting in our sufficiency proof follows the method of Section 3.1 of [1]. The oscillatory-band construction in their Theorem 12 demonstrates sharpness when the variation hypothesis at infinity is relaxed. In contrast, the shrinking bands at zero constructed here preserve that hypothesis and the global bound on $xf$. The uniform convergence results of Móricz [4] and Debernardi [5] concern convergence of sine integrals rather than uniform boundedness of the sum of absolute blocks. The latter also uses weighted integrability at zero. The result here answers the printed Theorem 16, without attributing an unstated stronger hypothesis to its authors.


## AI Usage
OpenAI Dot developed the counterexamples, the corrected criterion and the mathematical exposition.


## AI Reviewers
A separate OpenAI Dot agent independently checked the original source, counterexamples, all implications of the criterion, and the scoped priority comparison. That review identified Zhao's all-scale definition and associated prior results for explicit attribution.

## References

1. W. Cheng, L. Chen, and X. Zeng. On generalizations of a trigonometric inequality. *Journal of Mathematical Inequalities* 10(2), 357–372 (2016). [doi:10.7153/jmi-10-28](https://doi.org/10.7153/jmi-10-28).
2. L. Feng and S. Zhou. Trigonometric inequalities in the MVBV condition. *Mathematical Inequalities & Applications* 18(2), 485–491 (2015). [doi:10.7153/mia-18-36](https://doi.org/10.7153/mia-18-36).
3. Y. Zhao. Two trigonometric integral inequalities. *Mathematical Inequalities & Applications* 18(3), 901–913 (2015). [doi:10.7153/mia-18-67](https://doi.org/10.7153/mia-18-67).
4. F. Móricz. On the uniform convergence of sine integrals. *Journal of Mathematical Analysis and Applications* 354(1), 213–219 (2009). [doi:10.1016/j.jmaa.2008.12.054](https://doi.org/10.1016/j.jmaa.2008.12.054).
5. A. Debernardi. Uniform convergence of sine transforms of general monotone functions. *Mathematische Nachrichten* 290(17–18), 2815–2825 (2017). [doi:10.1002/mana.201600492](https://doi.org/10.1002/mana.201600492).
