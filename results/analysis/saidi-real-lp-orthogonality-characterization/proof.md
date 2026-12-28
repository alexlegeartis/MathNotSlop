# Real sequence-space orthogonality (2002)

Alexey Kravatskiy · Revised 28 December 2026

Research led by OpenAI Dot.

> **Paraphrase.** Under which conditions are two vectors in a real $\ell^p$ sequence space orthogonal in the sense of equal norms after independent sign changes?
>
> [Saidi, Problem 2, p. 104 (2002)](https://doi.org/10.1017/S0004972700020098)

**Theorem 1**. *Let $1\le p<\infty$, $S$ any subset of the positive integers and $a,b\in\ell_S^p(\mathbb R)$. The relation $\|a+tb\|_p=\|a-tb\|_p$ for all real $t$ holds exactly under the following conditions.*

-   *If $p\notin2\mathbb N$, for each $r>0$, $$\sum_{a_j/b_j=r}|b_j|^p=\sum_{a_j/b_j=-r}|b_j|^p ,$$ where the ratio is used only for $b_j\ne0$.*

-   *If $p=2m$, then $\sum_j a_j^{2m-k}b_j^k=0$ for $k=1,3,\dots,2m-1$.*

By homogeneity the desired relation means that $F(u,v)=\sum_j|u a_j+v b_j|^p$ is invariant under $(u,v)\mapsto(u,-v)$. For even $p$, expand the binomial polynomial; Hölder's inequality permits summing its coefficients absolutely, and the odd coefficients are exactly the stated moments.


## Direct consequence of Al-Hussaini's theorem

Suppose $p\notin2\mathbb N$. By homogeneity the norm relation is equivalent to $\|b+sa\|_p=\|b-sa\|_p$ for every real $s$. If $B=\sum_j|b_j|^p=0$, both conditions are automatic. Otherwise define the probability law

$$
\nu=B^{-1}\sum_{j:b_j\ne0}|b_j|^p\,\delta_{a_j/b_j},
$$

where $\delta_r$ is the unit point mass at $r$. The law has finite $p$th moment $B^{-1}\sum_{j:b_j\ne0}|a_j|^p$. Canceling coordinates with $b_j=0$ and dividing by $B$ gives

$$
\int |1+sr|^p\,d\nu(r)=\int |1-sr|^p\,d\nu(r)\qquad(s\in\mathbb R).
$$

[Al-Hussaini (1978), Theorem 3.1, p. 5](https://msp.org/pjm/1978/76-1/pjm-v76-n1-p01-s.pdf#page=6) establishes that these equalities determine the law for real random variables and $p>0$ not an even integer. Thus $\nu$ equals its reflection. Conversely reflection symmetry implies the norm relation. The equality of the masses at $r$ and $-r$ is just the ratio criterion.

## Alternative self-contained proof

For other $p$, write each nonzero pair $(a_j,b_j)=\pm\rho_j(\cos\theta_j,\sin\theta_j)$ with $\theta_j\in\mathbb R/\pi\mathbb Z$. The measure $\mu=\sum_j\rho_j^p\delta_{\theta_j}$ is finite since $\rho_j^p\le C_p(|a_j|^p+|b_j|^p)$. Thus $$F(\cos\phi,\sin\phi)=\int|\cos(\phi-\theta)|^p\,d\mu(\theta).$$ The indicated symmetry says the convolution agrees with that for the reflection of $\mu$ under $\theta\mapsto-\theta$. Classical cosine-transform injectivity [Neyman (1984)](https://doi.org/10.1007/BF02761158) for non-even $p$ makes this equivalent to reflection invariance of $\mu$.

For completeness, write $c_n=\int_{-\pi/2}^{\pi/2}\cos^p t\cos(2nt)\,dt$. The cosine addition formulas give $$\begin{aligned}
 c_{n-1}-c_n&=2\int_{-\pi/2}^{\pi/2}\cos^p t\sin t\sin((2n-1)t)\,dt,\\
 c_{n-1}+c_n&=2\int_{-\pi/2}^{\pi/2}\cos^{p+1}t\cos((2n-1)t)\,dt .
\end{aligned}$$ Integration by parts in the first using $(\cos^{p+1}t)'=-(p+1)\cos^p t\sin t$ gives $$c_n=\frac{p-2n+2}{p+2n}c_{n-1}.$$ All $c_n$ are nonzero since $p$ is not even and $c_0>0$. The kernel therefore has nonzero multipliers at every projective frequency. Vanishing convolution of a finite signed measure implies all its Fourier coefficients vanish, then the measure is zero by trigonometric polynomial density. This proves injectivity directly in dimension two.

For $b_j\ne0$, the direction is represented by $(a_j/b_j,1)$; reflection exchanges $r$ and $-r$, and the corresponding mass is $(1+r^2)^{p/2}\sum_{a_j/b_j=r}|b_j|^p$. The factor agrees at $r,-r$. Axial directions are fixed. Equality of masses is precisely the first criterion, also for dense countable sets of ratios by countable additivity. This finishes the proof.

# Related work and scope {#related-work-and-scope .unnumbered}

Saidi [Saidi (2002)](https://doi.org/10.1017/S0004972700020098) already obtains the complex characterization and, in the real two-coordinate case $p=4$, the two mixed-moment conditions. The non-even real criterion follows directly from Al-Hussaini's earlier theorem, and the even case is the elementary binomial expansion. The projective-circle proof above is an alternative derivation, not a claim of a new solution to the historical question or a new injectivity theorem.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the weighted-ratio reformulation through the classical cosine transform and derived the Fourier recurrence. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source definition, finite measure, multipliers and exact ratio equivalence. A subsequent source audit identified and verified the direct implication from Al-Hussaini (1978).

# Citation {#citation .unnumbered}

