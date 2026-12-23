# Original question

For a stationary point process $N$ let $X$ be the forward gap under its Palm probability, which views the process from a typical point. Kulik and Szekli (Kulik and Szekli 2001, abstract and p. 572) ask whether $\mathbb E^0 X^2=\infty$ implies long-range count dependence in the sense $$\limsup_{t\to\infty}\frac{\operatorname{Var}N(0,t]}{t}=\infty .$$ They proved it under positive dependence assumptions on Palm gaps. We construct a counterexample without those assumptions.

# Balanced cycles

Take a positive integer $G$ with $$\mathbb P(G\ge k)=\frac{1}{k^2\log(e k)},\qquad k\ge1.$$ Then $\mathbb E G<\infty$ and $\mathbb E G^2=\infty$. Concatenate independent cycles of length $2G$ in both directions. Each cycle has no points in its first $G$ units, and two per unit in the last $G$, at offsets $1/4$ and $3/4$. Take the stationary suspension: choose the cycle containing zero by length bias and choose the origin uniformly in that cycle, with independent original cycles on either side. The suspension measure averages Lebesgue position in an ordinary cycle and divides by $2\mathbb E G$, so is translation invariant. An event invariant under all translations is also invariant under the i.i.d. base shift, which gives ergodicity.

Each cycle contains exactly its length in points. The resulting process is simple of intensity one, with $N(0,t]\le2t+2$. The last point in each cycle has forward gap $G_{\mathrm{next}}+1/2$ and such points have intensity $1/(2\mathbb E G)$. Their contribution to the ordinary point Palm expectation is $$\frac{\mathbb E(G+1/2)^2}{2\mathbb E G}=\infty .$$ Every other forward gap is $1/2$.



**Theorem 1**. *More generally, if $G$ has tail $\mathbb P(G>x)\sim x^{-2}L(x)$ with $L$ positive and slowly varying, then $$\operatorname{Var}N(0,t]\ \sim\
         \frac{4\log2}{\mathbb E G}\,tL(t).$$ In particular the displayed example has $\operatorname{Var}N(0,t]/t\to0$, despite the infinite Palm second moment.*



# Exact variance asymptotics

Let $\widetilde N(0,t]$ be the integral of the rate profile equal to zero on each first half-cycle and two on the second. Its mean is $t$, as is the mean count. The two quantities agree on complete cycles and differ by an absolute bounded amount on at most two partial cycles. Put $$r_g(u)=-\min(u,2g-u)\ \ (0\le u\le2g),\qquad r_g(u)=0\ \ \text{otherwise}.$$ If $S_j$ are the cycle starts, set $R(v)=\sum_j r_{G_j}(v-S_j)$. At most one profile is nonzero at a time, and $$\widetilde N(0,t]-t=R(t)-R(0).$$ Write $H_t(g)=\int_{\mathbb R}[r_g(u+t)-r_g(u)]^2du$. Expanding the squared change, and applying Campbell’s formula to the marked cycle starts, gives $$\label{cross}
 \operatorname{Var}\widetilde N(0,t]
  =\frac{\mathbb E H_t(G)}{2\mathbb E G}
       -2\mathbb E[R(0)R(t);\,0,t\text{ in different cycles}].$$ This expands the increments of the profiles, not the possibly nonsquare-integrable individual $R(0)$.

The cross term in <a href="#cross" data-reference-type="eqref" data-reference="cross">[cross]</a> is lower order. On different cycles the residual length to the first cycle boundary $b\in[0,t]$ bounds $|R(0)|$; in particular $|R(0)|\le\min(G^*,t)$, where $G^*$ has the length-biased law. Conditional on the original cycle and $b$, the process from $b$ restarts with ordinary cycles. Its expected absolute profile at any $s\le t$ is at most $$\sum_{j=0}^{\lfloor s\rfloor}\mathbb E[G\,{\mathbf{1}}_{\{2G\ge s-j\}}],$$ because each integer $j$ can be a renewal start at most once and the new mark is independent of being a start. The size-biased tail and these summands are bounded by $C_\eta(1+v)^{-1+\eta}$ at argument $v$, for each $\eta>0$, by regular variation. Hence both this sum and $\mathbb E\min(G^*,t)$ are $O(1+t^\eta)$. Taking $\eta<1/3$, the cross term is $o(tL(t))$.

By scaling, $H_t(g)=t^3H_1(g/t)$. For $s>0$ the profile integral is $$H_1(s)=
 \begin{cases}
 4s^3/3,&0<s\le1/2,\\
 4s^3/3-(2s-1)^3/3,&1/2<s\le1,\\
 2s-1,& s\ge1 .
 \end{cases}$$ For $s\le1/2$ the two triangles do not overlap. For $1/2<s\le1$ their overlap product integral is $(2s-1)^3/6$. For $s\ge1$ the two interior ramp pieces at absolute difference one have total length $2(s-1)$; the two outer intervals and the interval crossing the peak contribute $1/3$ each. Direct integration on the three ranges now gives $$\int_0^\infty H_1(s)s^{-3}\,ds
 =\frac23+\left(4\log2-\frac{13}{6}\right)+\frac32=4\log2.$$

Regular variation gives the vague convergence $$\frac{t^2}{L(t)}\,\mathbb P(G/t\in ds)\ \longrightarrow\ 2s^{-3}\,ds
 \quad\text{on }(0,\infty).$$ The integrals against $H_1$ also converge. For $G\le\epsilon t$, use $H_t(G)=O(G^3)$ and the tail-sum bound $\mathbb E[G^3;G\le u]=O(uL(u))$; for $G>Rt$, use $H_t(G)=O(t^2G)$ and $\mathbb E[G;G>u]=O(L(u)/u)$. These regular-variation bounds give normalized errors $O(\epsilon)$ and $O(1/R)$ in the limit at fixed cutoffs. Therefore $\mathbb E H_t(G)/(tL(t))\to8\log2$. Equation <a href="#cross" data-reference-type="eqref" data-reference="cross">[cross]</a> gives the claimed constant for the integral profile. Its bounded discrepancy from the count changes the variance by only $O(1+\sqrt{tL(t)})$, proving the theorem.

# The surviving borderline bound

For a stationary simple process with intensity $\lambda>0$, Palm inversion gives $$\mathbb P(N(0,t]=0)\ \ge\ \lambda\mathbb E^0(X-t)_+.$$ Each gap contributes the length of starts from which a $t$-interval fits before the next point. An empty stationary component only adds to the left-hand side. On the void event the count differs from its mean by $\lambda t$. Hence $$\sum_{j\ge0}2^{-j}\operatorname{Var}N(0,2^j]
 \ \ge\ \lambda^3\mathbb E^0\sum_{j\ge0}2^j(X-2^j)_+ .$$ For $X\ge4$, one of the powers is between $X/4$ and $X/2$, giving at least $X^2/8$. Thus the sum diverges whenever the Palm second moment is infinite, even though its terms can tend to zero. Similarly $\int_1^\infty t^{-2}\operatorname{Var}N(0,t]\,dt=\infty$. The balanced construction realizes regularly varying rates $tL(t)$ when $L$ tends to zero and $\int^\infty L(v)\,dv/v=\infty$, by choosing an integer tail asymptotic to the decreasing function $2\int_x^\infty L(v)v^{-3}\,dv\sim x^{-2}L(x)$.

# Related Work

The renewal and positive-association results that motivate the question are discussed in (Kulik and Szekli 2001). Daley, Rolski and Vesilo (Daley, Rolski, and Vesilo 2000) bound the count exponent $H$ and the Palm moment index $\kappa$ by $2H+\kappa\ge3$, forcing long-range count dependence when $\kappa<2$. Our example has $\kappa=2$ and $H=1/2$, with infinite second moment at that borderline. The void comparison is consistent with their moment-index argument. No claim is made about mixing or other notions of dependence.

# AI Usage

OpenAI Dot developed the balanced regenerative construction, triangular-profile variance computation and universal dyadic consequence of the Palm void formula.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original wording, stationary suspension and Palm gap, the cross term and regular-variation truncation, and the integral yielding $4\log2$.





Daley, D. J., T. Rolski, and Rein Vesilo. 2000. “Long-Range Dependent Point Processes and Their Palm–Khinchin Distributions.” *Advances in Applied Probability* 32 (4): 1051–63. <https://doi.org/10.1239/aap/1013540347>.





Kulik, Rafał, and Ryszard Szekli. 2001. “Sufficient Conditions for Long-Range Count Dependence of Stationary Point Processes on the Real Line.” *Journal of Applied Probability* 38 (2): 570–81. <https://doi.org/10.1239/jap/996986763>.




