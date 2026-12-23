# Original question

In the model of (D. Aldous 2015, sec. 1.1 and Open Problem 7, p. 25), a team with strength $x$ beats one with strength $y$ with probability $W(x-y)$, where $W:\mathbb R\to(0,1)$ is continuous and strictly increasing, $W(-z)+W(z)=1$, and $W(z)\to1$ as $z\to+\infty$. For a strength law $G$ define $$f_G(x)=\int W(x-y)\,dG(y).$$ The problem asks for the weak closure of the laws of $f_G(X)$, $X\sim G$, when $G$ has a density and $W$ varies. Aldous observed the necessary convex-order condition. This is separate from the finite-league Open Problem 6.

For a law $\nu$ on $[0,1]$, let $Q$ be its quantile and set $A(a)=\int_0^a Q(u)\,du-a^2/2$.



**Theorem 1**. *For every fixed admissible $W$, $\nu$ is the score law of some real-valued strength distribution if and only if $$\int_0^1 Q(u)\,du=\tfrac12,\qquad A(a)>0\quad(0<a<1).$$ The strength distribution is then unique up to translation. With the original requirement that strengths have a density, the exact score laws, as $W$ varies, are the absolutely continuous laws satisfying these strict inequalities; the logistic link alone realizes all of them. Their weak closure is the class dominated by $\mathrm{Uniform}[0,1]$ in convex order.*



# Cuts and finite problems

For a strength quantile $x:(0,1)\to\mathbb R$, the nondecreasing score quantile is $$q_x(u)=\int_0^1 W(x(u)-x(v))\,dv.$$ It has mean $1/2$, and for any $0<a<1$, $$\label{cross}
 \int_0^a q_x(u)\,du-\frac{a^2}{2}
   =\int_0^a\int_a^1 W(x(u)-x(v))\,dv\,du>0.$$ The same-side square uses the symmetry of $W$. This proves necessity.

Conversely, suppose $Q$ satisfies the strict cuts. Let $q_i$ be its average on the $i$-th of $n$ equal intervals, and put $b_i=n(q_i-\tfrac12)$. The total of the $b_i$ is zero. For every nonempty proper subset $H\subset\{1,\ldots,n\}$, $\sum_{i\in H}b_i<|H|(n-|H|)/2$. Indeed the sum is largest for the largest $b_i$, and passing to their complement gives a bottom grid cut.

Let $\phi(s)=\int_0^s(W(v)-\tfrac12)\,dv$, an even strictly convex function satisfying $\phi(s)=|s|/2+o(|s|)$. Minimize $$\sum_{i<j}\phi(x_i-x_j)-\sum_i b_i x_i
 \qquad\text{on }\sum_i x_i=0.$$ For coordinates ordered by a permutation $\pi$, write $d_k=x_{\pi_{k+1}}-x_{\pi_k}\ge0$. Then $$\frac12\sum_{i<j}|x_i-x_j|-\sum_i b_i x_i
  =\sum_{k<n}d_k\left[\frac{k(n-k)}2-\sum_{j>k}b_{\pi_j}\right].$$ The bracket has a positive lower bound over the finitely many proper subsets. The $o(|s|)$ term costs at most $\eta\sum_{i<j}|x_i-x_j|+C_{\eta,n}$ for each $\eta>0$. Taking $\eta$ small gives coercivity. The minimum satisfies $$q_i=\frac1n\sum_{j=1}^n W(x_i-x_j).$$ Here the self term is $W(0)=1/2$; the gradient sums to zero by translation invariance. The same strictly increasing function of $x_i$ appears at each $i$, so the minimizing coordinates are sorted in the order of the $q_i$.

# The continuum inverse

Regard the discrete solution as a nondecreasing step function $x_n$ and translate one median coordinate to zero. Its score function is the step function of the grid averages $Q_n$, which tends to $Q$ almost everywhere. Apply Helly selection to the monotone bounded functions $\arctan x_n$ to obtain a subsequence converging almost everywhere to a monotone extended-real strength $x$. The median normalization confines any mass at $-\infty$ to the lower half and at $+\infty$ to the upper half.

If the set where $x=-\infty$ has positive measure $a$, it is an initial interval of length $0<a<1$. For almost every pair $u<a<v$, the difference $x_n(u)-x_n(v)$ tends to $-\infty$. Bounded convergence in <a href="#cross" data-reference-type="eqref" data-reference="cross">[cross]</a> at the cut $a$ gives $A(a)=0$, a contradiction. A positive mass at $+\infty$ gives the same contradiction at the lower endpoint of its terminal interval. Thus $x$ is finite almost everywhere. Bounded convergence in the score equation yields $q_x=Q$ almost everywhere.

For uniqueness let $x,y$ be two solutions of the quantile equation and write $d=x-y$. Test the difference of the equations against the bounded function $\arctan d$ and symmetrize. This gives $$0=\frac12\int_{(0,1)^2}
 \begin{aligned}[t]
 &[W(x(u)-x(v))-W(y(u)-y(v))]\\[-2pt]
 &\qquad{}\cdot[\arctan d(u)-\arctan d(v)]\,du\,dv .
 \end{aligned}$$ The integrand is nonnegative, and is positive when $d(u)\ne d(v)$, by strict increase. Hence $d$ is constant almost everywhere. Strength quantiles therefore give the same law up to translation. No strength moment assumption was used.

# Exact density range and closure

Suppose $G$ has a density $g$. If $\mu_W$ has CDF $W$, the score map $f_G$ is the CDF of the convolution $\mu_W*G$, with density $h(z)=\int g(z-y)\,\mu_W(dy)$. In fact $h>0$ almost everywhere. Otherwise there is a set $E$ of positive finite Lebesgue measure on which $h=0$. Then $I(y)=\int_E g(z-y)\,dz$ is nonnegative and continuous by $L^1$ translation continuity, and has zero integral against $\mu_W$. Since $\mu_W$ has full support, $I$ must vanish identically, whereas its Lebesgue integral equals $|E|$. Therefore $h>0$ almost everywhere. The pushforward of $h(z)\,dz$ by $f_G$ is uniform measure. Consequently the inverse image under $f_G$ of any Lebesgue-null set in $(0,1)$ is null, so $f_G(X)$ is absolutely continuous.

Conversely, use the fixed-link theorem with logistic $W$ and an absolutely continuous strict-cut target $\nu$. The resulting $f_G$ is Lipschitz and strictly increasing. For a null Borel set $E\subset\mathbb R$, $f_G(E)$ is null, hence $G(E)=\nu(f_G(E))=0$. Thus the constructed strength distribution has a density.

Finally the usual quantile criterion for convex order below $\mathrm{Uniform}[0,1]$ is mean $1/2$ and $A(a)\ge0$ for all $a$, a weakly closed condition. For any quantile with that condition and $0<\epsilon<1$, put $$Q_\epsilon(u)=(1-\epsilon)^2Q(u)+\epsilon(1-\epsilon)u+\epsilon/2.$$ It has mean $1/2$, with cut gap $(1-\epsilon)^2 A(a)+\epsilon a(1-a)/2>0$. Its increments have slope bounded below by $\epsilon(1-\epsilon)$, so its law is absolutely continuous. Each $Q_\epsilon$ is therefore realized with a strength density and the same logistic link, and $Q_\epsilon\to Q$. This proves the claimed closure.

# Related Work

Joe (Joe 1988) and Aldous–Kolesnik (D. J. Aldous and Kolesnik 2022) already give the finite-league mean-score result and its Bradley–Terry realization. That finite theorem also suggests the closure here by grid approximation. Thörnblad (Thörnblad 2016) characterizes score functions for unrestricted tournament kernels. Our additional claims are exact realizability and uniqueness in the continuum with a prescribed difference link, and the exact density-class range, not a new finite theorem or an unrestricted-kernel characterization.

# AI Usage

OpenAI Dot developed the finite-to-continuum inverse construction, the cut argument preventing escape, the bounded uniqueness test, and the exact density-class characterization.

# AI Reviewers

An independent OpenAI Dot pass checked the exact original wording, finite coercivity, median-tightness argument, uniqueness, convolution density and closure.





Aldous, David. 2015. “Mathematical Probability Foundations of Dynamic Sports Ratings.” <https://www.stat.berkeley.edu/~aldous/157/Papers/aldous_sports_draft.pdf#page=25>.





Aldous, David J., and Brett Kolesnik. 2022. “To Stay Discovered: On Tournament Mean Score Sequences and the Bradley–Terry Model.” *Stochastic Processes and Their Applications* 150: 844–52. <https://doi.org/10.1016/j.spa.2019.10.011>.





Joe, Harry. 1988. “Majorization, Entropy and Paired Comparisons.” *The Annals of Statistics* 16 (2): 915–25.





Thörnblad, Erik. 2016. “Tournament Limits: Degree Distributions, Score Functions and Self-Converseness.” <https://arxiv.org/abs/1611.09579>.




