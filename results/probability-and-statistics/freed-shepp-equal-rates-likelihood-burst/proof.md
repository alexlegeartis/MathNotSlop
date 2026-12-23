# Original question and result

The hidden Markov chain jumps $1\to2$ at rate $\mu>0$ and $2\to1$ at rate $\nu>0$. Conditional on its trajectory, observations are Poisson with rate $\alpha_i$ in state $i$. For a fixed finite prefix of positive interarrival gaps, Freed and Shepp computed the upper envelope $Q^*$ of the likelihood ratio between the two possible initial states. Their Question 4 asks (Freed and Shepp 1982, sec. 4, p. 35):

> Explain the discontinuity of $Q^*$ at $\alpha_1=\alpha_2$. (See (3.7).)

They already identify the jump in (3.7) and point to closely spaced future arrivals. We give the exact probability scale of these bursts and the limit in the absence of an order-one deviation.

Set $\kappa=\mu+\nu$ and let $\alpha_1=a_\delta+\delta$, $\alpha_2=a_\delta$, where $\delta\downarrow0$ and $a_\delta\to a>0$. Let $R_\delta$ be the likelihood ratio of the *entire* future observation law given hidden initial state 1 versus state 2.



**Theorem 1**. *Under either hidden initial state, and uniformly over mixtures in the moment and probability estimates, there is a thinning coupling in which $$\delta^{-1}\log R_\delta \longrightarrow
 Z=\int_0^\infty e^{-\kappa t}(a^{-1}\,dP(t)-dt)
 \quad\text{in every }L^q,\quad 1\le q<\infty,$$ where $P$ is a rate-$a$ Poisson process. In particular, $\mathbb EZ=0$ and $\operatorname{Var}Z=1/(2a\kappa)$. For every $b>0$, $$\label{eq:rare}
 \lim_{\delta\downarrow0}
 \frac{\delta}{\log(1/\delta)}
 \log\Pr(\log R_\delta\ge b)=-ab.$$ Moreover $\log R_\delta\ge-\delta/(2\sqrt{\mu\nu})$, whereas its essential supremum is infinite for each $\delta>0$.*



# The two filters

For a fixed observed history, write $q_t^i$ for the posterior probability of state 1 under initial state $i$. Between arrivals the forward equation gives $$\dot q=\nu(1-q)-\mu q-\delta q(1-q),$$ and an arrival multiplies the odds by $1+\delta/a_\delta$. The filters enter $(0,1)$ for $t>0$ and remain strictly ordered by the scalar flow and the strictly increasing jump map. Let $u_i=\log(q_t^i/(1-q_t^i))$ and $D=u_1-u_2$. Jumps leave $D$ unchanged. Between them, $$\dot D=-2\sinh(D/2)
  \bigl(\mu e^{(u_1+u_2)/2}+\nu e^{-(u_1+u_2)/2}\bigr)
 \le -4\sqrt{\mu\nu}\sinh(D/2).$$ Put $c=2\sqrt{\mu\nu}$. It follows that $(\tanh(D/4))'\le-c\tanh(D/4)$. Applying the inequality from any positive time and then letting that time go to zero gives $$0\le q^1_{t-}-q^2_{t-}\le \tanh(D_{t-}/4)\le e^{-ct}.$$ The first upper bound is the maximum difference between two logistic probabilities at a fixed logit gap.

The forward likelihood update, under continuous no-arrival survival and size-biasing at each arrival, is $$\label{eq:ln}
 \log R_{\delta,T}
 =\int_0^T
   \log\frac{a_\delta+\delta q^1_{t-}}{a_\delta+\delta q^2_{t-}}\,dN_t
     -\delta\int_0^T(q_t^1-q_t^2)\,dt .$$ Its jump integrand is in $[0,\delta e^{-ct}/a_\delta]$. Thus the log has an absolutely convergent infinite-time version and lies between $-\delta/c$ and $(\delta/a_\delta)W$, where $W=\int_0^\infty e^{-ct}\,dN_t$. Conditional on the hidden chain, $N$ is dominated by a rate-$(a_\delta+\delta)$ Poisson process. Consequently $W$ has every exponential moment, and $\exp(\log R_{\delta,T})$ has an integrable common majorant under the denominator law. Uniform integrability of the finite-time likelihood martingale proves that its limit is the infinite-time likelihood. The positive lower bound makes the two laws equivalent.

# The ordinary scale and the burst scale

Construct $N$ and the reference process $P$ from common Poisson rain by marking points below their respective intensities. On $[0,T]$ the probability of different histories is at most $T(|a_\delta-a|+\delta)$. For each fixed finite history, the probability-coordinate filter equations converge to the equal-rate equations, whose difference is $e^{-\kappa t}$. Dividing <a href="#eq:ln" data-reference-type="eqref" data-reference="eq:ln">[eq:ln]</a> by $\delta$ therefore gives the stated limit on $[0,T]$ in probability. The common bounded-rate Poisson clock dominates every scaled term on that interval, giving convergence in all finite $L^q$. After $T$, the scaled absolute tail is bounded by $$a_\delta^{-1}\int_T^\infty e^{-ct}\,dN_t+e^{-cT}/c,$$ with $L^q$ norm $O(e^{-cT})$ uniformly for small $\delta$. This proves the full limit and, by the Poisson variance formula, the given variance.

For the upper bound in <a href="#eq:rare" data-reference-type="eqref" data-reference="eq:rare">[eq:rare]</a>, Poisson domination and $e^{\theta z}-1\le z(e^\theta-1)$ for $0\le z\le1$ give $$\mathbb E e^{\theta W}
 \le \exp\bigl[(a_\delta+\delta)(e^\theta-1)/c\bigr].$$ The event in <a href="#eq:rare" data-reference-type="eqref" data-reference="eq:rare">[eq:rare]</a> forces $W\ge w=a_\delta b/\delta$. Chernoff’s inequality at $\theta=\log w$ yields log probability at most $-w\log w+O(w)$.

For the lower bound fix $\eta>0$ and choose $j=j(\delta)$ with $j\log(1+\delta/a_\delta)\to b+\eta$. Require exactly $j$ arrivals in a small fixed interval $[0,u]$. For any placement of those points, the ordered-arrival density under state 1 is at least $e^{-\mu u}(a_\delta+\delta)^je^{-(a_\delta+\delta)u}$, the contribution from no hidden jump. Under state 2 it is at most $$a_\delta^je^{-a_\delta u}
   \bigl[1+\nu u(1+\delta/a_\delta)^j\bigr]:$$ separate the no-jump case, then use the at-most-$\nu u$ chance of a jump and the rate bounds. Thus $$\begin{aligned}
 \log R_{\delta,u}\ge{}&
  j\log(1+\delta/a_\delta)-(\mu+\delta)u\\
 &-\log\bigl(1+\nu u(1+\delta/a_\delta)^j\bigr).
\end{aligned}$$ Take $u$ small enough to make the two losses together at most $\eta/3$ for all sufficiently small $\delta$. Future likelihood can lose at most $\delta/c$, so the count event implies $\log R_\delta\ge b$. Its probability under every initial mixture is at least $e^{-(a_\delta+\delta)u}(a_\delta u)^j/j!$, by conditioning on the hidden path. Stirling’s formula and $\delta j\to a(b+\eta)$ give the lower exponent $-a(b+\eta)$; send $\eta$ to zero. For any fixed $\delta>0$, let $j\to\infty$ and choose $u_j\le j^{-1}$ with $\nu u_j(1+\delta/a_\delta)^j\le j^{-1}$. The same log lower bound diverges on events of positive probability, proving the unbounded essential supremum.

# What happens after a fixed prefix

Fix a prefix of positive interarrival gaps having total time $t>0$. Write $L_i^\delta$ for its density and $p_i^\delta$ for its posterior state 1 probability under initial state $i$. All are continuous at $\delta=0$, by the finite product of no-arrival transition matrices followed by intensity weighting, and $p_1^\delta>p_2^\delta$. Conditioning on the terminal hidden state gives the full likelihood as $F_\delta(R_\delta)$, where $$F_\delta(r)=\frac{L_1^\delta}{L_2^\delta}
     \frac{1-p_1^\delta+p_1^\delta r}{1-p_2^\delta+p_2^\delta r}.$$ This is increasing, and the future observation law conditional on the prefix is a mixture of the two start laws. Equivalence of the two laws and the burst argument give $Q^*=F_\delta(\infty)$ for $\delta>0$. Put $\pi_1=\nu/\kappa$. At zero contrast, $L_1^0=L_2^0$ and $$p_1^0=\pi_1+(1-\pi_1)e^{-\kappa t},
 \qquad p_2^0=\pi_1(1-e^{-\kappa t}).$$ Thus $Q^*\to p_1^0/p_2^0>1$ from positive contrast, although $Q^*=1$ at zero. The lower endpoint tends to $1$, since $\operatorname*{ess\,inf}R_\delta$ lies between $e^{-\delta/c}$ and $1$ (the latter by mean one under the denominator law).

Let $1<h<p_1^0/p_2^0$ and write $r_h=F_0^{-1}(h)>1$, using the zero-contrast formula as a function of its formal argument. Then $F_\delta^{-1}(h)\to r_h$. Monotonicity and <a href="#eq:rare" data-reference-type="eqref" data-reference="eq:rare">[eq:rare]</a> at $\log r_h\pm\epsilon$ give the conditional limit $$\lim_{\delta\downarrow0}\frac{\delta}{\log(1/\delta)}
   \log\Pr\bigl(F_\delta(R_\delta)\ge h\mid\text{prefix}\bigr)
   =-a\log r_h.$$ At the ordinary scale, $\delta^{-1}[\log F_\delta(R_\delta)-\log F_\delta(1)]
 \to e^{-\kappa t}Z$ in $L^q$: the derivative of $\log F_\delta(e^z)$ at zero is $p_1^\delta-p_2^\delta$ and its second derivative is uniformly bounded, a difference of two tilted Bernoulli variances. Swapping the two states and reciprocating the likelihood gives the corresponding reverse approach.

# Related work

The envelope and its jump are already in Freed and Shepp (Freed and Shepp 1982, (2.26)–(2.34), (3.7)), including the qualitative burst explanation. The result here quantifies both the ordinary observation scale and the order-one rare-event scale in that same model. The [companion note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/probability-and-statistics/freed-shepp-poisson-odds) treats Question 2 and the literal equal-jump proposal in Question 3, not Question 4.

# AI Usage

OpenAI Dot developed the two-filter contraction estimate, the fixed-horizon thinning limit with uniform tail control, and the matching deterministic and Poisson burst bounds. It checked the fixed-prefix transfer against the original expressions.

# AI Reviewers

An independent OpenAI review checked the exact primary question and the known envelope, the logit inequality, the infinite-horizon likelihood, both rare-event bounds, and the posterior-prefix calculation.





Freed, D. S., and L. A. Shepp. 1982. “A Poisson Process Whose Rate Is a Hidden Markov Process.” *Advances in Applied Probability* 14 (1): 21–36. <https://doi.org/10.2307/1426731>.




