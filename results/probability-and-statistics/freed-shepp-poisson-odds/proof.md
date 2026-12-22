# Original questions

An unobserved continuous-time chain with generator $Q$ modulates the Poisson rate $\alpha_i$ in state $i$. Freed and Shepp (Freed and Shepp 1982) consider the likelihood ratio for the initial state given successive gaps $x_1,\ldots,x_K$. Their two-state bounds $q_K^*,Q_K^*$ are the extrema over possible future continuations, and $\tau_K=x_1+\cdots+x_K$ is the observed time. The two questions treated here are:

> Does $Q_K^*/q_K^*\to1$ if $\tau_K\to\infty$? Do likelihood and posterior odds remain monotone in each gap under the uniform hidden-state jump probabilities (2.48)? *[Freed and Shepp, §4, Question 2 (1982)](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Poisson-process-hidden-markov.pdf#page=16); [the specific monotonicity proposal preceding Question 3](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Poisson-process-hidden-markov.pdf#page=11)*

The second proposal is stated in terms of hidden jump probabilities. The authors suggest lumping, but equal jump probabilities do not by themselves make different emission rates into two observable rate classes. Our example has three distinct rates and does not contradict the two-state theorem when a genuine two-class reduction is available.

# Two-state envelopes

Write $D=\operatorname{diag}(\alpha_i)$, $C=Q-D$ and $F(t)=e^{Ct}D$. The latter is the first-gap likelihood density matrix: the killed semigroup accounts for no observed event, and $D$ gives the rate of the event at the endpoint (Freed and Shepp 1982, (2.6)). For a gap prefix the likelihood vector is $$F(x_1)\cdots F(x_K)w ,$$ where $w=\mathbf1$ for the finite record, and $w$ is the tail likelihood vector for a continuation.

Suppose first that both emission rates are positive. Denote the two positive jump rates by $\beta_1,\beta_2$. Along the flow $e^{Ct}$, the log odds $u=\log(v_1/v_2)$ satisfy $u'=\beta_1 e^{-u}-\beta_2 e^u+C_{11}-C_{22}$. For ordered log odds $u_-\le u_+$ set $d=u_+-u_-$ and $m=(u_++u_-)/2$. Then $$d'=-2\sinh(d/2)(\beta_1e^{-m}+\beta_2e^m)
       \le-4\sqrt{\beta_1\beta_2}\sinh(d/2).$$ Thus $\tanh(d/4)$ decreases by a factor at most $e^{-2\sqrt{\beta_1\beta_2}\,t}$. A factor $D$ shifts both log odds by the same amount. Applying the prefix factors to any two tail vectors, and taking their supremal separation, gives the bound $$\tanh\!\left(\tfrac14\log(Q_K^*/q_K^*)\right)
           \le e^{-2\sqrt{\beta_1\beta_2}\,\tau_K}.$$ Boundary tail vectors are reached by approximation. This proves Question 2 for every nonaccumulating deterministic gap sequence. If one emission rate is zero, the first event determines its hidden state and the first likelihood matrix has rank one, so the two bounds already coincide.

# Three-state nonmonotonicity

Take $Q_{ii}=-1,\ Q_{ij}=1/2$ for $i\ne j$, exactly the uniform jump case. Let $D_M=\operatorname{diag}(1,2,M)$, $C_M=Q-D_M$, and set $t=10/M^2$. For a positive tail vector $w$, define $$Z(y)=e^{C_M t}D_Me^{C_M y}D_Mw,\qquad
 R_w(y)=Z_2(y)/Z_1(y).$$ Only the second gap $y$ varies. Fixed positive prior odds multiply $R_w$ by a constant. Set $z=e^{C_M t}D_M^2w$ and $d=e^{C_M t}D_MC_MD_Mw$, so the right log-derivative at zero is $d_2/z_2-d_1/z_1$.

For $i=1,2$, the $i$th row of $e^{C_Mt}-I-tC_M$ is $O(M^{-3})$ in $\ell^1$. Indeed the $i$th row of $C_M$ is bounded, and the $\ell^\infty$ operator norm of $C_M$ is $O(M)$; sum the Taylor terms from order two. For the finite record $w=\mathbf1$, the low entries of $D_M^2w$ are $1,4$, while its third is $M^2$. Hence $z_1\to6,z_2\to9$. The low entries of $D_MC_MD_Mw$ divided by $M$ tend to $1/2,1$, and its third divided by $M^3$ tends to $-1$. The same row expansion gives $d_1/M\to-9/2,d_2/M\to-4$, so $$R_{\mathbf1}(0)\longrightarrow\frac32,\qquad
      M^{-1}(\log R_{\mathbf1})'(0)
                    \longrightarrow\frac{11}{36}>0.$$

To compare with large gaps, let $v_M$ be the positive Perron eigenvector of the symmetric matrix $C_M$, normalized by $v_{M,1}=1$, and let $\lambda_M$ be its eigenvalue. Here $C_M=\tfrac12\mathbf1\mathbf1^\top-
\operatorname{diag}(5/2,7/2,M+3/2)$, so $\lambda_M\in[-2,-1]$ by Rayleigh quotients and $$v_{M,2}=\frac{\lambda_M+5/2}{\lambda_M+7/2},\qquad
 v_{M,3}=\frac{\lambda_M+5/2}{\lambda_M+M+3/2}.$$ The third coordinate tends to zero, and every limit in the leading block is its positive Perron pair. Thus $\lambda_M\to(-5+\sqrt2)/2$, $v_{M,2}\to r=\sqrt2-1$, and $Mv_{M,3}\to c=\sqrt2/2$. For every fixed $M$ and $w>0$, as $y\to\infty$ the odds tend to the coordinate ratio of $e^{C_Mt}D_Mv_M$. As $M\to\infty$ this endpoint tends to $2r<1$: $D_Mv_M$ is bounded and $e^{C_Mt}=I+O(M^{-1})$. For large fixed $M$ the finite odds therefore rise just to the right of zero, but eventually fall below their initial value. They are not monotone on positive gaps.

There is also a nonmonotone infinite continuation. First take the ideal tail $w=v_M$. The same row expansion gives $z_1\to1,z_2\to4r$. The low entries of $D_MC_MD_Mv_M$ tend to $-2+r+c/2$ and $1-12r+c$, and the third entry divided by $M^2$ tends to $-c$. Thus the first two entries gain a correction $-5c$, and $$(\log R_{v_M})'(0)\longrightarrow
     \frac{1-12r-4c}{4r}-(-2+r-9c/2)
     =\sqrt2-\frac34>0 .$$ The initial ratio tends to $4r>1$, and its large-gap endpoint also tends to $2r<1$. Fix $M$ large enough for these strict inequalities. To realize a tail arbitrarily close to $v_M$, append a long gap $s$ and then repeat a fixed positive gap $g$. If $w_g$ is the right Perron vector of the positive matrix $F(g)$, the resulting limiting tail is proportional to $F(s)w_g$, which tends projectively to $v_M$ as $s\to\infty$. At one fixed sufficiently large $s$, continuity preserves the strict rise and eventual decline. All compared observations have positive gaps and the same infinite tail.

# Related Work

Freed and Shepp (Freed and Shepp 1982) established the first-gap matrix, the continuation envelopes and two-state monotonicity. The envelope proof uses classical projective contraction ideas; see Le Gland and Oudjane (Le Gland and Oudjane 2004) for general hidden-state filtering and Cohen and Fausti (Cohen and Fausti 2023) for pathwise continuous-time Wonham contraction. The example above concerns the proposed *coordinate monotonicity*, not a failure of stability or of the two-state results.

# AI Usage

OpenAI Dot applied log-odds contraction to the exact continuation envelopes and developed the three-state asymptotic construction, including its infinite-tail limit.

# AI Reviewers

An independent OpenAI reviewer verified the exact original scope, the deterministic contraction, the derivative calculations and the Perron limits. The proof does not rely on numerical tests.





Cohen, Samuel N., and Eliana Fausti. 2023. “Exponential Contractions and Robustness for Approximate Wonham Filters.” <https://arxiv.org/abs/2305.02256>.





Freed, D. S., and L. A. Shepp. 1982. “A Poisson Process Whose Rate Is a Hidden Markov Process.” *Advances in Applied Probability* 14 (1): 21–36. <https://doi.org/10.2307/1426731>.





Le Gland, François, and Nadia Oudjane. 2004. “Stability and Uniform Approximation of Nonlinear Filters Using the Hilbert Metric and Application to Particle Filters.” *The Annals of Applied Probability* 14 (1): 144–87.




