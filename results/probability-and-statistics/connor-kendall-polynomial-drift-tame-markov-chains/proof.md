# Every Markov chain satisfying the polynomial drift condition is tame (2006)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The question

Let $X=(X_n)_{n\ge0}$ be a discrete-time, time-homogeneous, aperiodic Harris-recurrent Markov chain on a Polish space, with transition kernel $P$. A measurable set $C$ is small if some integer $m\ge1$, constant $\epsilon>0$, and probability measure $\nu$ satisfy $P^m(x,A)\ge\epsilon\nu(A)$ for every $x\in C$ and measurable $A$.

Connor and Kendall's Condition PE is the existence of a finite measurable function $V\ge1$, a small set $C$ with $M=\sup_C V<\infty$, and constants $0<a<1$ and $b,c>0$ such that

$$PV\le V-cV^a+b1_C.$$

In Definition 14, a chain is *tame* if for some finite measurable scale $W\ge1$, small sublevel $C'=\{W\le D\}$, and nondecreasing

$$
F(z)=\begin{cases}1&z\le D,\\ \lceil\lambda z^\delta\rceil&z>D,\end{cases}
\qquad \lambda>0,\quad 0\le\delta<1,
$$

the sampled chain satisfies

$$
P^{F(W(x))}W(x)\le\beta W(x)+B1_{C'}(x),\qquad
\log\beta<\frac{\log(1-\delta)}{\delta},
$$

where $0<\beta<1$, $B<\infty$. We use $0<\delta<1$. The scale $W$ need not equal $V$. A chain that is not tame is called wild.

> There exists a chain satisfying Condition PE which is wild.

[Connor and Kendall, Perfect simulation for a class of positive recurrent Markov chains, revised November 2006, Conjecture 23](https://warwick.ac.uk/fac/sci/statistics/staff/academic-research/kendall/personal/ppt/446.pdf#page=29); [arXiv v3 (2007), p.27](https://arxiv.org/pdf/math/0601174v3#page=27); journal version p.806. [Connor's thesis (2007), Conjecture 5.36, p.163](https://www-users.york.ac.uk/~sbc502/SBC-thesis.pdf#page=173) reiterates the same question.

## Theorem

Suppose that $X$ satisfies Condition PE. For every $r\in(1-a,1)$ and $\beta\in(0,1)$ there exist $\lambda\ge1$, $D<\infty$, and $B<\infty$ such that with $W=V^r$, $\delta=(1-a)/r$, $C'=\{W\le D\}$ and $F$ as above, $C'$ is small and the drift inequality holds for every $x$. Consequently every PE chain is tame, refuting Conjecture 23.

## Proof

Put $q=1-a$ and let $\tau=\inf\{n\ge0:X_n\in C\}$. For $x\notin C$, the concave tangent inequality and Jensen give

$$
PV^q(x)\le V(x)^q+qV(x)^{q-1}(PV(x)-V(x))
\le V(x)^q-cq.
$$

Iteration up to $\tau$ yields

$$
\mathbb E_x[V(X_{n\wedge\tau})^q]+cq\,\mathbb E_x[n\wedge\tau]\le V(x)^q.
$$

Taking $n\to\infty$ in the time term gives

$$\mathbb E_x\tau\le V(x)^q/(cq). \tag{1}$$

This is also the original Corollary 9. Since $PV\le V$ outside $C$, the nonnegative process $V(X_{n\wedge\tau})$ is a supermartingale, and hence at finite deterministic times

$$\mathbb E_x[V(X_n)1_{\{\tau>n\}}]\le V(x). \tag{2}$$

The global inequality $PV\le V+b$ gives $P^sV\le V+bs$ by induction.

Fix $q<r<1$, put $W=V^r$, $\delta=q/r$, and choose $\lambda\ge1$ so large that $(cq\lambda)^{-(1-r)}\le\beta/2$. For $x\notin C$ set $t=\lceil\lambda V(x)^q\rceil$. Hölder's inequality and (1)–(2) imply

$$
\begin{aligned}
\mathbb E_x[W(X_t)1_{\{\tau>t\}}]
&\le \big(\mathbb E_x[V(X_t)1_{\{\tau>t\}}]\big)^r
\mathbb P_x(\tau>t)^{1-r}\\
&\le W(x)\left(\frac{V(x)^q}{cq\,t}\right)^{1-r}
\le\tfrac\beta2W(x).
\end{aligned}
$$

For the complementary event, condition on $\tau=k\le t$ and $X_k$. By the strong Markov property and Jensen's inequality,

$$
\mathbb E_x[W(X_t)1_{\{\tau=k\}}]\le
\mathbb P_x(\tau=k)(M+b(t-k))^r .
$$

Summing gives $\mathbb E_x[W(X_t)1_{\{\tau\le t\}}]\le(M+bt)^r$. Since $t\le\lambda V(x)^q+1$,

$$
\frac{(M+bt)^r}{W(x)}\le
\left(\frac{M+b}{V(x)}+b\lambda V(x)^{q-1}\right)^r
\longrightarrow0
\quad(V(x)\to\infty).
$$

Choose $D\ge M^r$ sufficiently large that the last ratio is at most $\beta/2$ whenever $W(x)>D$. Adding the two expectations gives $P^tW(x)\le\beta W(x)$ outside $C'=\{W\le D\}$. Here $t=\lceil\lambda W(x)^\delta\rceil$ with $0<\delta<1$.

It remains to show that $C'$ is small. By (1), with $\tau=0$ on $C$, $\mathbb E_x\tau$ is bounded uniformly on $C'$. Thus for some integer $N\ge1$ the probability of hitting $C$ by time $N$ is at least $1/2$, uniformly on $C'$. If $P^m(y,A)\ge\epsilon\nu(A)$ on $C$, then

$$P^{m+k}(x,A)\ge\epsilon\mathbb P_x(\tau=k)\nu(A)\qquad(0\le k\le N).$$

Averaging the inequalities for $k=0,\ldots,N$ shows that

$$
\frac1{N+1}\sum_{k=0}^N P^{m+k}(x,A)
\ge\frac{\epsilon}{2(N+1)}\nu(A)\quad (x\in C').
$$

Therefore $C'$ is petite, and for an irreducible aperiodic chain every petite set is small ([Meyn and Tweedie (1993), Theorem 5.5.7](https://doi.org/10.1007/978-1-4471-3267-7)). The same argument works if $V$ is bounded and $D$ includes its whole range.

On $C'$ set $F=1$. Jensen gives $PW(x)\le(D^{1/r}+b)^r$ there, so $B=(D^{1/r}+b)^r$ suffices for the full drift. The function $F$ is nondecreasing because $\lambda\ge1$. The successive sampling times $\theta_0=0$, $\theta_{j+1}=\theta_j+F(W(X_{\theta_j}))$ are finite stopping times with state transition $P^{F(W(x))}(x,\cdot)$.

Finally, choose $\beta=\tfrac12(1-\delta)^{1/\delta}$. This satisfies the strict logarithmic inequality in Definition 14. Consequently the chain is tame. $\square$

## Related Work

[Connor and Kendall (2007)](https://arxiv.org/abs/math/0601174v3) already establish the hitting-time bound (Corollary 9), the stopped-to-unstopped comparison (Theorem 19), bounded-jump tameness (Theorem 21), and tameness for $a>3/4$ (Theorem 22). The discussion after Theorem 22, p.803, explicitly notes that every PE chain can be adaptively subsampled to obtain geometric drift, but the stricter tameness condition was not verified throughout the range. [Connor's thesis (2007), Theorem 5.28](https://www-users.york.ac.uk/~sbc502/SBC-thesis.pdf#page=161), reduces the threshold to approximately 0.704 by a Hölder estimate on an unconditional $V^a$ moment in Eq. (5.44). [Connor and Fort (2009), Proposition 4.2](https://arxiv.org/pdf/0901.2453v2#page=9), further prove tameness for $a>1/2$ using the scale $V^a$ and their complementary exponent. Their general weighted-convergence criterion does not give the requisite larger target power from the one-step PE condition alone.

The new step is the first-moment estimate on paths not yet hitting the small set, (2), and its interpolation with the hitting-time tail. This allows every $r\in(1-a,1)$, including the range where $r>a$, with arbitrarily small $\beta$ and no assumption on a global $V^r$ moment.

[Douc et al. (2004), Theorem 2.8](https://arxiv.org/abs/math/0407122), obtain weighted subgeometric convergence; the subsequent multistep and stopping-time criteria of [Zurkowski, Yüksel and Linder (2015), Theorem III.6](https://arxiv.org/pdf/1312.4210v2#page=8) and [Song and Chen (2025), Eq. (1.3), Theorems 2.1–2.5](https://doi.org/10.1360/SSM-2024-0267) derive convergence rates from supplied multistep drifts. Song and Chen discuss tame chains in connection with an already assumed state-dependent geometric drift and a relation between the scale and the sampling time. Their conclusion, algebraic ergodicity, is not the reverse construction established here.

[Connor and Kendall's correction (2007)](https://arxiv.org/abs/0711.0804v1) removes an incorrect general stopping-time subsampling assertion and revises the domination argument, without changing the tameness definition or sufficient conditions. Our estimates use finite deterministic $t$ at each initial state. They also imply the corrected weak drift condition $PW\le W+b^r1_C$ by Jensen and subadditivity. No construction or implementation of a perfect-simulation algorithm is asserted; nor do we claim that every chain merely exhibiting polynomial convergence is tame.

## AI Usage

OpenAI Dot developed the stopped-moment interpolation and the proof of the tameness criterion.

## AI Reviewers

A separate OpenAI Dot agent independently checked the exact original question, the complete probabilistic proof and its hypotheses, and the relevant prior results.
