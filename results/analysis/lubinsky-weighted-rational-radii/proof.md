# The question

Lubinsky (Lubinsky 2002, Problem 2, Eq. (4.3)) asks for a lower estimate of the linear measure of $$G_R=\left\{0<r<1:\quad
 r^{a(m+n)}\frac{\max_{|z|=r}|R(z)|}{\min_{|z|=r}|R(z)|}
 <\lambda^{m+n}\right\},$$ where $a\ge0,\ \lambda>0$, and the degrees of the numerator and denominator are at most $m,n$, respectively. We take $R$ nonzero and $N=m+n>0$; the strict set is empty for $N=0$. Radii through singularities may be discarded from the measure.

Write $s=\log\lambda$ and $K(t)=\log\coth(|t|/2)$ for $t\ne0$, with $K(0)=+\infty$. For any probability measure $\mu$, write $U_\mu(x)=\int K(x-y)\,d\mu(y)$. Let $L_N$ be the supremum of $L>0$ for which there are $N$ centers $y_j\in[0,L]$, with repetitions allowed, satisfying $$\frac1N\sum_{j=1}^N K(x-y_j)-ax\ge s
 \qquad(0\le x\le L).$$ Define $L_*$ in the same way using $U_\mu$ for any probability measure on $[0,L]$.

#### Theorem.

The best lower bound for $|G_R|$ at fixed $m,n$ is $e^{-L_N}$. The best bound uniform over degrees is $e^{-L_*}$. Except in the trivial case $a=0,\lambda\le1$, an explicit bound in both cases is $$|G_R|\ \ge\ e^{-\ell},\qquad \int_0^\ell (s+ax)_+\,dx=\frac{\pi^2}{2}.$$ In the trivial case the sharp bound is zero. In the nontrivial case the sharp quantities are determined by convergent upper and lower finite optimization problems.

# Proof of the sharp bounds

Change variables to $r=e^{-x}$. If a nonzero root or pole has magnitude $e^{-y}$, its contribution to the logarithm of the ratio is bounded by $\log((r+e^{-y})/|r-e^{-y}|)=K(x-y)$. A missing or zero root or pole makes no contribution. Conversely, for any $N$ prescribed centers, put $m$ positive real roots and $n$ negative real poles with the corresponding magnitudes. Every maximum is attained at $-r$ and every minimum at $r$, so the bound is exact.

Let $E$ be the set of bad $x\ge0$, and set $L=|E|$. If necessary first truncate $E$ to a bounded set. The map $F(x)=|E\cap[0,\max(x,0)]|$ is $1$-Lipschitz and $F(x)\le x$ for $x\ge0$. Send each center $y$ to $F(y)$, and add arbitrary centers for any missing factors. Since $K$ decreases with distance, at every $F(x)$ with $x\in E$ the resulting empirical potential is at least $s+aF(x)$. The image $F(E)$ is dense in $[0,L]$, and the empirical superlevel is closed, including its singular points. Thus $L\le L_N$. Moreover $\int_E e^{-x}\,dx\le 1-e^{-L}$, since $e^{-x}$ decreases. Conversely, aligned roots and poles for any feasible interval give a bad set containing that interval. Taking suprema proves exactness at fixed degrees.

For the explicit bound, the potential is nonnegative, and $$\int_0^L(s+ax)_+\,dx
 \le \int_E (s+ax)_+\,dx \le \int_{\mathbb R} K(t)\,dt=\frac{\pi^2}{2}.$$ The first inequality uses monotonicity and the last equality follows by integrating the series $K(t)=2\sum_{j\ge0}e^{-(2j+1)|t|}/(2j+1)$.

For sharpness uniformly over degrees, start with any feasible $\mu$ on a positive-length interval. Scaling the interval and measure by $0<\kappa<1$ yields uniform strict slack: for $0<d\le L$, $K(\kappa d)-K(d)$ has positive infimum, with limiting value $-\log\kappa$ at zero, and the term $-ax$ also improves. By compactness, one sufficiently high continuous truncation of $K$ retains this slack everywhere. Approximation by equal-weight empirical measures then retains feasibility, because the truncated kernels are uniformly continuous on the compact interval of pairs. Letting $\kappa\uparrow1$ proves sharpness.

# Finite determination

For fixed $L>0$, maximize the threshold $s$ in the feasibility condition. Partition $[0,L]$ into equal bins $I_i$ of width $h$ and optimize over bin masses $w_j$ with sum one. For fixed $N$, require $Nw_j$ to be integers. A lower problem uses coefficient $\inf_{x\in I_i,y\in I_j}K(x-y)$ and the right endpoint for the term $ax$. An upper problem uses coefficient $$\sup_{y\in I_j}\frac1h\int_{I_i}K(x-y)\,dx$$ and the row midpoint for $ax$. In the upper coefficient the supremum occurs at the point of $I_j$ nearest the midpoint of $I_i$, by evenness and monotonicity of the kernel. These problems give certified bounds on the maximal threshold.

The lower values converge: for any strictly smaller feasible target, continuous truncation retains a strict margin on the compact interval, which is preserved by uniform continuity in the binned problem. For the upper bounds, put optimizing bin masses at the bin midpoints and take a weakly convergent subsequence. Uniformly in each column, the row-width-weighted error in replacing its suprema by the actual midpoint kernel averages tends to zero. Indeed, the $O(1)$ rows within $2h$ of the column midpoint contribute $O(h(1+|\log h|))$, since the singularity is logarithmic. On the other rows, the sum is bounded by the integral of $K(|t|-h)-K(|t|)$ over $|t|>2h$, also $O(h(1+|\log h|))$. Test row inequalities against nonnegative continuous functions. Integrated kernels depend continuously on the column location by $L^1$-translation continuity, so the limiting measure satisfies the required inequality almost everywhere.

This implies the inequality everywhere. At a point $x$ of finite potential, the average potential on a shrinking interval about $x$ converges to $U_\mu(x)$ by dominated convergence. For centers at distance $d\ge2\delta$, where $\delta$ is the averaging radius, use the bound $K(d/2)\le K(d)+O(1)$. For $d<2\delta$, the logarithmic singularity gives the same bound on the averaged kernel. Infinite-potential points already satisfy the inequality. The limit measure remains empirical in the fixed-$N$ case. This proves convergence of upper and lower bounds. The interval scaling argument gives strict threshold comparisons on either side of $L_N$ or $L_*$, so the limits yield arbitrarily tight brackets for the sharp bound.

# Related Work

Lubinsky (Lubinsky 2001, sec. 2) already uses alignment and interval compression in the unweighted case and obtains the sharp degree-uniform condenser formula. The weighted question in (Lubinsky 2002) was posed in a manuscript dated September 2000 and published in 2002. The present argument extends the compression to its weighted ratio and gives the fixed-degree and degree-uniform finite characterizations.

# AI Usage

OpenAI Dot developed the logarithmic compression with the linear external term, the sharp fixed-degree characterization, and the convergent finite bounds. The result uses no numerical experiment.

# AI Reviewers

An independent OpenAI research agent checked the original formulation, the relation to the 2001 unweighted result, the weighted compression, sharpness and convergence of both discretizations.





Lubinsky, D. S. 2001. “Sharp Estimates for the Maximum over Minimum Modulus of Rational Functions.” *Proceedings of the American Mathematical Society* 129 (12): 3519–29. <https://doi.org/10.1090/S0002-9939-01-06268-2>.





———. 2002. “Some Polynomial Problems Arising from Padé Approximation.” *Rendiconti Del Circolo Matematico Di Palermo (2), Supplemento* 68: 49–63. <https://lubinsky.math.gatech.edu/Research%20papers/MarathProcPaper168.pdf>.




