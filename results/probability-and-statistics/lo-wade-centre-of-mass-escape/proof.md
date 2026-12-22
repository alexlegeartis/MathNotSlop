# Original question

For iid increments $X_1,X_2,\dots$ in $\mathbb R^d$, write $S_j=\sum_{i=1}^j X_i$ and $G_n=n^{-1}\sum_{j=1}^n S_j$. Lo and Wade asked for a moment-free lower escape exponent (Lo and Wade 2019).

> “Suppose that $\operatorname{supp} X$ is not contained in a one-dimensional subspace of $\mathbb R^d$. Then $$\liminf_{n\to\infty}\frac{\log\|G_n\|}{\log n}
>  \ge \frac12,\qquad \text{a.s.}$$ ” *[Lo and Wade, Conjecture 1.9, p. 4 (2017)](https://arxiv.org/pdf/1708.04470v1#page=4)*

# Result and proof



**Theorem 1**. *Under the hypothesis of Conjecture 1.9, for every fixed $a>1$ there is a deterministic $c>0$ such that almost surely $$\|G_n\|\ge c\,\frac{\sqrt n}{(\log n)^a}
    \qquad\text{for all sufficiently large }n.$$ In the plane, with $M_n=\sum_{i\le n}X_iX_i^{\mathsf T}$, the proof gives $\|M_n^{-1/2}G_n\|\ge c_a(\log n)^{-a}$ eventually for a deterministic $c_a>0$.*



It suffices to project onto the plane spanned by two independent support vectors, since this does not increase $\|G_n\|$. In that plane, choose small fixed neighborhoods of these vectors, each of positive probability. For every unit vector $u$, one of the two neighborhoods has $|u^{\mathsf T}x|$ uniformly bounded below. Their positive linear frequencies imply $\lambda_{\min}(M_n)\ge c_0 n$ eventually, by the strong law. It remains to prove the bound in the norm defined by $M_n$.

#### A conditional density bound.

For a list $x_1,\dots,x_m$ spanning $\mathbb R^D$, $D=1$ or $2$, put $Q=\sum_i x_ix_i^{\mathsf T}$, $s=Q^{-1/2}\sum_i x_i$. Let $U_i$ be independent uniforms on $[0,1]$. The law of $$Y=Q^{-1/2}\sum_i (U_i-\tfrac12)x_i$$ is an even log-concave density with covariance $I/12$: it is the linear image of the uniform law on a cube. Its density is bounded by $C\exp(-c\|y\|)$, with constants depending only on $D$. Here is a short justification of this standard fixed-dimensional bound (Lovász and Vempala 2007, sec. 5.4). Scale to covariance $I$ and let $f$ be the density, $m_0=f(0)$, and $K=\{f\ge m_0/e\}$. Along rays, $f(x)\le e m_0\exp(-\|x\|_K)$, where $\|\cdot\|_K$ is the gauge of $K$. Integration over the dilates of $K$ and the lower bound on $K$ give $m_0|K|\asymp_D 1$. For a unit vector $u$, let $b=\max_{x\in K}u^{\mathsf T}x$. The same integration bounds the second moment in direction $u$ above by $C_D m_0|K|b^2$. The subset $(3/4)x_*+(1/4)K$, where $u^{\mathsf T}x_*=b$, gives the matching lower bound since $u^{\mathsf T}x\ge b/2$ there. Thus all widths of $K$ are bounded above and below, proving the density estimate. Consequently, for any $0<\rho\le1$, $$(1+\|s\|)\,\mathbb P(\|Y+s/2\|\le3\rho)\le C\rho^D .
 \label{eq:density}$$ The factor $1+\|s\|$ is absorbed by the exponential density bound.

#### A Poisson time bound.

Adjoin independent rate-one exponential gaps $E_i$, and set $T_j=\sum_{i\le j}E_i$ and $N_t=\#\{j:T_j\le t\}$. Write $$S(t)=S_{N_t},\quad M(t)=M_{N_t},\quad
 A(t)=\int_0^t S(u)\,du.$$ Put $R(t)=\|M(t)^{-1/2} A(t)/t\|$ where $M(t)>0$. The integral $A$ is continuous at jumps; $M(t)$ includes the arriving increment. At a fixed time $t$, conditional on $N_t$ and the unordered multiset of increments, the arrival times can be assigned independently and uniformly on $[0,t]$ before sorting. Therefore $M(t)^{-1/2}A(t)/t$ has the shifted law in <a href="#eq:density" data-reference-type="eqref" data-reference="eq:density">[eq:density]</a>, with $s=M(t)^{-1/2}S(t)$. At time $T_j=t$, condition instead on $T_j$, the unordered first $j-1$ increments, and the new increment $X_j$. There are $j-1$ such uniforms, and $A(T_j)/T_j$ has no contribution from $X_j$.

For deterministic $N\ge2$ we claim $$\mathbb P\bigl(M(N)>0,\ \exists t\in[N,2N]:R(t)\le\rho\bigr)
 \le C\rho+Ce^{-cN}.
 \label{eq:window}$$ Outside probability $Ce^{-cN}$, the Poisson counts at $N$ and $2N$ restrict all jumps in the window to indices $N/2\le j\le 3N$. Set $\ell_j=X_j^{\mathsf T}M_j^+X_j$, with $+$ denoting the pseudoinverse. These numbers lie in $[0,1]$. The sum of the $j$ analogous terms using the same $M_j^+$ is $\operatorname{rank}(M_j)$. Exchangeability gives $\mathbb E\ell_j\le 2/j$, so the sum of their expectations over this deterministic index range is bounded.

Let $h(r)=\max(\rho,\min(r,2\rho))$. The probability of $R(N)\le2\rho$ with $M(N)>0$ is $O(\rho^2)$. Otherwise reaching $R(t)\le\rho$ requires total variation of $h(R)$ at least $\rho$. Between jumps its speed is bounded by $$t^{-1}\bigl(\|M(t)^{-1/2}S(t)\|+2\rho\bigr)
      \boldsymbol 1_{\{R(t)\le2\rho\}} .$$ Integrating <a href="#eq:density" data-reference-type="eqref" data-reference="eq:density">[eq:density]</a> for $M(t)>0$ over $N\le t\le2N$ bounds the expected continuous variation by $C\rho^2$.

At jump $j$, write $M_+=M_j,\ M_-=M_{j-1}$, $x=X_j$, $Z=A(T_j)/T_j$, and $R_\pm=\|M_\pm^{-1/2}Z\|$. On the event under study $M_->0$. Since $xx^{\mathsf T}\preceq\ell_j M_+$, $$M_+\succeq M_-\succeq (1-\ell_j)M_+,\qquad R_+\le R_- .$$ If $\ell_j\le1/2$ and the jump changes $h$, then $R_+<2\rho$, $R_-\le2\sqrt2\rho$, and the change is at most $C\rho\ell_j$. With the old multiset and the new mark fixed, <a href="#eq:density" data-reference-type="eqref" data-reference="eq:density">[eq:density]</a> gives probability $O(\rho^2)$ for that bound on $R_-$. The sum of expected small-jump variation is thus $O(\rho^3)$. If instead $\ell_j>1/2$, choose a unit $v\perp x$. When $h$ changes, the bound $R_+<2\rho$ gives $$|v^{\mathsf T}Z|\le 2\rho\sqrt{v^{\mathsf T}M_+v}
                  =2\rho\sqrt{v^{\mathsf T}M_-v}.$$ The conditional one-dimensional bound is $O(\rho)$. The chance that any such jump changes $h$ is at most $C\rho\sum_j\mathbb P(\ell_j>1/2)=O(\rho)$. Markov’s inequality for the remaining variation establishes <a href="#eq:window" data-reference-type="eqref" data-reference="eq:window">[eq:window]</a>. Finally $M(N)>0$ except with exponentially small probability, since both fixed support neighborhoods appear in the Poisson sample except with that probability. On dyadic windows, use $\rho=k^{-a}$, $N=2^k$. Borel–Cantelli gives $R(t)\ge c'_a(\log t)^{-a}$ for all sufficiently large $t$.

#### Return to the discrete walk.

The Poisson time estimate does not by itself control the original discrete weights. Conditional on the unordered first $n$ increments with $M_n>0$, the vectors $v_i=M_n^{-1/2}X_i$ are uniformly permuted, with $\|v_i\|\le1$, $\sum_i v_i v_i^{\mathsf T}=I$. For either coordinate, center by the population mean to get numbers $y_i$ with $|y_i|\le2$, $\sum_i y_i=0$, $\sum_i y_i^2\le1$. For any prefix of length $j$ and $\theta=\pm1/2$, sampling without replacement has exponential moment at most $(n^{-1}\sum_i e^{\theta y_i})^j\le e^C$. The first bound is Maclaurin’s inequality (or Hoeffding’s comparison (Hoeffding 1963, Theorem 4)); the second is Taylor’s inequality and the bound on $\sum_i y_i^2$. A union bound over prefixes and Borel–Cantelli give $$\max_{j\le n}\bigl\|M_n^{-1/2}(S_j-(j/n)S_n)\bigr\|
      \le C\log n
 \label{eq:permutation}$$ almost surely for all sufficiently large $n$.

Consider only indices with $\|M_n^{-1/2}G_n\|\le1$. Averaging <a href="#eq:permutation" data-reference-type="eqref" data-reference="eq:permutation">[eq:permutation]</a> bounds $\|M_n^{-1/2}S_n\|$ by $C\log n$, and then all standardized prefix sums obey the same bound. Conditional on the ordered increment sequence, these are deterministic coefficients for the independent clocks. For $|u|\le1/2$, $\log\mathbb E e^{u(E_j-1)}\le u^2$. At tilt $1/\sqrt n$ per coordinate, a sufficiently large threshold $C\sqrt n(\log n)^2$ for the weighted sum has conditional failure probability at most $C e^{-c(\log n)^2}$. Thus conditional Borel–Cantelli yields, at all such large indices, $$\left\|\frac1n\sum_{j=1}^n
       (E_j-1)M_n^{-1/2}S_{j-1}\right\|
           =O\bigl(n^{-1/2}(\log n)^2\bigr).$$ Since $A(T_n)=\sum_{j=1}^n E_jS_{j-1}$, the mean sum differs from $nG_n$ by $-S_n$. Using $T_n/n\to1$, the bound on $R(T_n)$ therefore implies $\|M_n^{-1/2}G_n\|\ge c_a(\log n)^{-a}$ eventually on the considered indices. On the other indices this holds directly. The resulting event depends only on the increments, proving the discrete claim.

# Related Work

Grill (Grill 1988) proved an integral test for simple symmetric walks. Lo and Wade (Lo and Wade 2019, Theorem 1.8) proved the diffusive exponent for centered lattice laws with finite nondegenerate covariance. Hu, Wang, and Dong (Hu, Wang, and Dong 2025) study almost-sure central limit and iterated-logarithm results under strong approximation conditions. These do not give the moment-free lower escape result here. The argument uses standard log-concavity and sampling without replacement; the key step is the variation bound in the changing empirical norm. The separate one-dimensional recurrence classification question is not addressed.

# AI Usage

OpenAI Dot developed the proof using Poisson arrival times, the two estimates for changes of the empirical norm, and conditional control of the independent clock error.

# AI Reviewers

An independent OpenAI research agent checked the original formulation, the conditional laws at deterministic and arrival times, both bounds for changes of the empirical norm, and the return to deterministic discrete weights.





Grill, Karl. 1988. “On the Average of a Random Walk.” *Statistics & Probability Letters* 6 (5): 357–61. <https://doi.org/10.1016/0167-7152(88)90013-2>.





Hoeffding, Wassily. 1963. “Probability Inequalities for Sums of Bounded Random Variables.” *Journal of the American Statistical Association* 58 (301): 13–30. <https://doi.org/10.1080/01621459.1963.10500830>.





Hu, Zhishui, Wei Wang, and Liang Dong. 2025. “Strong Approximations in the Almost Sure Central Limit Theorem and Limit Behavior of the Center of Mass.” *Stochastic Processes and Their Applications* 182: 104570. <https://doi.org/10.1016/j.spa.2025.104570>.





Lo, Chak Hei, and Andrew R. Wade. 2019. “On the Centre of Mass of a Random Walk.” *Stochastic Processes and Their Applications* 129 (11): 4663–86. <https://doi.org/10.1016/j.spa.2018.12.007>.





Lovász, László, and Santosh Vempala. 2007. “The Geometry of Logconcave Functions and Sampling Algorithms.” *Random Structures & Algorithms* 30 (3): 307–58. <https://doi.org/10.1002/rsa.20135>.




