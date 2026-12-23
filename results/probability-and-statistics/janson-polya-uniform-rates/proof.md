# Question

Fix $q\ge2$ colors, reinforcement $a>0$, and initial masses $x_{0,i}=a\alpha_i>0$. Let $Y_{n,i}$ count the draws of color $i$ in the first $n$ draws and $X_{n,i}=x_{0,i}+aY_{n,i}$. The limiting vector $W$ has Dirichlet law with parameter $\alpha=(\alpha_1,\ldots,\alpha_q)$. Janson (Janson 2020, Remark 1.7), having proved sharp orders for fixed parameters, asked:

> *We conjecture that the constant $C$ can be chosen uniformly for, say, all $\mathbf x_0$ with $a/2\le x_i\le2a$.*

His upper bounds cover the minimal $L_p$ distances $\ell_p$, $1\le p\le\infty$, for the vectors and their coordinates, as well as coordinate Kolmogorov–Smirnov and Lévy distances.



**Theorem 1**. *For every fixed $q\ge2$ and $0<\underline\alpha\le\overline\alpha<\infty$, there is a uniform constant for all these upper bounds on $\alpha\in[\underline\alpha,\overline\alpha]^q$. In fact $$\ell_\infty(Y_n/n,W)\le C/n,\qquad
 \ell_\infty(X_n/|X_n|,W)\le C/n .$$ For either type of coordinate proportion and $W_i$, the Lévy distance is at most $C/n$ and the Kolmogorov–Smirnov distance at most $$C n^{-\rho_i},\qquad \rho_i=\min\{\alpha_i,\sum_{j\ne i}\alpha_j,1\}.$$*



The couplings below concern the distribution at each $n$, not the distance along the original urn trajectory to its own almost sure limit.

# A uniform scalar estimate

Let $U\sim\operatorname{Beta}(\alpha,\beta)$ and $Y$ have the corresponding beta-binomial law with $n$ trials. Both parameters range over a fixed positive compact interval. Through this section all implicit constants are uniform on that interval.

Put $a_j=\Gamma(j+\alpha)/\Gamma(j+1)$. Exact telescoping gives $$A_j:=\sum_{i=0}^j a_i=\frac{\Gamma(j+\alpha+1)}{\alpha\Gamma(j+1)},\qquad
 B_j:=\frac{(j+1)^\alpha}{\alpha},\qquad
 D_j:=A_j-B_j=O((j+1)^{\alpha-1}).$$ Here the final estimate follows from the uniform gamma ratio expansion on compact shift ranges, by Stirling’s formula. Set $A_{-1}=B_{-1}=0$. For $0\le k\le n/2$, $n\ge4$, let $g(x)=(n-x)^{\beta-1}$, $0\le x\le k+1$. On this interval $g=O(n^{\beta-1})$ and $|g'|=O(n^{\beta-2})$. The exact mass at $j\le k$ is $$\frac{\Gamma(n+1)}{\Gamma(n+\alpha+\beta)\mathrm B(\alpha,\beta)}
 a_j\,\frac{\Gamma(n-j+\beta)}{\Gamma(n-j+1)}
 =\frac{n^{1-\alpha-\beta}}{\mathrm B(\alpha,\beta)}a_jg(j)(1+O(1/n)).$$ Abel summation, before inserting the normalization, gives $$\begin{aligned}
 \sum_{j=0}^k[a_j-(B_j-B_{j-1})]g(j)
 &= D_k g(k)+\sum_{j=0}^{k-1}D_j(g(j)-g(j+1))\\
 &=O\big(n^{\beta-1}(k+1)^{\alpha-1}
            +n^{\beta-2}(k+1)^\alpha\big).
\end{aligned}$$ The sum of $(j+1)^{\alpha-1}$ is $O((k+1)^\alpha)$ uniformly since $\alpha$ stays away from zero. Replacing $g(j)$ by $g(x)$ on each cell $[j,j+1]$ against $x^{\alpha-1}dx$ costs $O(n^{\beta-2}(k+1)^\alpha)$, as does the relative $O(1/n)$ replacement in the mass formula. With $F$ the beta CDF, this proves $$\left|\mathbb P(Y\le k)-F((k+1)/n)\right|
 \le C n^{-\alpha}(k+1)^{\alpha-1},\qquad k\le n/2. \label{eq:scalar}$$

# A horizontal sandwich

Extend $F$ by zero and one outside $[0,1]$. Write $z=k+1$. For $z\ge2D$ and $n\ge8(D+1)$, the beta density on $[(z-D)/n,(z+D)/n]$ is bounded below by $c(z/n)^{\alpha-1}$, uniformly. Indeed these points are within fixed positive factors of $z/n$ and are below $7/8$. Both CDF shifts by $D/n$ therefore change $F(z/n)$ by at least $cD n^{-\alpha}z^{\alpha-1}$. Choose the constant $D$ so this dominates <a href="#eq:scalar" data-reference-type="eqref" data-reference="eq:scalar">[eq:scalar]</a>.

For $z<2D$, that estimate gives $\mathbb P(Y\le k)\le C'(z/n)^\alpha$; the beta CDF satisfies $F(w)\ge c'w^\alpha$ for $0\le w\le3/4$. Take a larger constant $M\ge2D$ such that $c'(1+M/(2D))^{\underline\alpha}\ge C'$. Then, for sufficiently large $n$, $F((z+M)/n)$ bounds $\mathbb P(Y\le k)$ from above, and the negatively shifted lower bound is zero. Enlarging the final constant handles all remaining, bounded $n$. Reflect $Y$ to $n-Y$ and interchange $\alpha,\beta$ to cover the other half. Thus $$F((k-C)/n)\le\mathbb P(Y\le k)\le F((k+C)/n)
 \quad(0\le k\le n).$$ Taking both variables by the same uniform quantile level yields $|Y/n-U|\le(C+1)/n$ almost surely. The extra one accounts for the lower end of each discrete quantile interval.

# All colors and distances

Use the conditional splitting of the Dirichlet-multinomial law as in Janson (Janson 2020, sec. 4). Couple the first count with $U_1\sim\operatorname{Beta}(\alpha_1,\sum_{i>1}\alpha_i)$ by the scalar result. Conditional on $Y_{n,1}$, the remaining counts have the Dirichlet-multinomial law with $m=n-Y_{n,1}$ trials and the remaining parameters. Couple them inductively with $V\sim\operatorname{Dir}(\alpha_2,\ldots,\alpha_q)$ using fresh randomness. For every $m$, including zero, take the same Dirichlet marginal, ensuring $V$ is independent of the first pair. Then $W=(U_1,(1-U_1)V)$ has the prescribed Dirichlet law. For $m>0$ each remaining coordinate error is at most $$|Y_{n,1}/n-U_1|+(m/n)\,C_{q-1}/m .$$ For $m=0$ all remaining counts vanish and $1-U_1\le C/n$ already. The one-color case is trivial. The parameters in every scalar step remain in a fixed positive compact interval depending on $q$; induction proves the uniform coupling. In fixed dimension the norm chosen inside the minimal $L_p$ distance only affects this constant. Moreover $$X_n/|X_n|=(\alpha+Y_n)/(n+\textstyle\sum_i\alpha_i)$$ differs uniformly from $Y_n/n$ by $O(1/n)$.

For a beta variable with parameters $(\alpha,\beta)$, every interval of length $h\le1$ has mass at most $C h^{\min(\alpha,\beta,1)}$ uniformly on positive compact parameter sets: split at $1/2$, integrate the endpoint power on the corresponding half, and use bounded density where its exponent is nonnegative. The horizontal coupling sandwich thus gives the stated Kolmogorov–Smirnov estimate; the Lévy bound follows directly. These are all upper constants from Remark 1.7.

The matching lower orders are uniform as well. On an interior compact interval the beta density is uniformly positive; the expected distance to the discrete support lattice is bounded below by a constant times its mesh, which is comparable to $1/n$. A grid gap there also forces Lévy distance at least a constant times that mesh: the discrete CDF is constant across the gap, while two interior points, even after shifting by a small fraction of its length, have beta probabilities separated by a comparable amount. The Kolmogorov–Smirnov distance is at least half the largest discrete atom. The two endpoint masses are respectively comparable to $n^{-\alpha}$ and $n^{-\beta}$ by uniform gamma ratios, and the largest mass is at least $1/(n+1)$. Bounded $n$ can be absorbed in uniform constants by the same interior density argument on a gap of definite length.

# Related Work

Goldstein and Reinert (Goldstein and Reinert 2013) obtained the fixed-parameter two-color Wasserstein rate using Stein’s method. Janson established the fixed-parameter rates in all the distances of the question and proved the conditional splitting induction. The new scalar uniformity estimate uses cumulative generalized binomial coefficients before estimating errors, rather than separate treatments on either side of parameter one.

# AI Usage

OpenAI Dot developed the telescoping/Abel uniform estimate and horizontal quantile control, extended it to all the rates in the question, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the source scope, uniform gamma ratio estimates, boundary cases, conditional splitting including zero remaining trials, and all metric bounds. No human or proof-assistant verification is claimed.





Goldstein, Larry, and Gesine Reinert. 2013. “Stein’s Method for the Beta Distribution and the Pólya–Eggenberger Urn.” *Journal of Applied Probability* 50 (4): 1187–1205.





Janson, Svante. 2020. “Rate of Convergence for Traditional Pólya Urns.” *Journal of Applied Probability* 57 (4). <https://doi.org/10.1017/jpr.2020.59>.




