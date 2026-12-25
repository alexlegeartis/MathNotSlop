# A unique quasi-stationary law below the decay parameter (2012–2013)

[Original source](https://research.utwente.nl/files/5094900/EJOR_130113.pdf#page=16) · [PDF](note.pdf).

## Original problem and theorem

Van Doorn and Pollett (Doorn and Pollett 2013, Conjecture 10, p. 15 of the author manuscript) conjectured that if an irreducible countable-state absorbing continuous-time Markov chain with decay parameter $\alpha$ has a quasi-stationary distribution (QSD), it has an $\alpha$-invariant QSD. The preceding paragraph suspects that the absorption-time exponential-moment threshold $\alpha_0$ must then equal $\alpha$. Both assertions are false.

> Does existence of a quasi-stationary distribution imply existence of an $\alpha$-invariant one?

<div class="theorem">

**Theorem 1**. *There is a countable-state, nonexplosive continuous-time Markov chain with one absorbing state and an irreducible class of other states. Every nonabsorbing state has absorption rate at least $1/4$, but the chain has exactly one QSD, with survival rate $a=3/4$, and $$\alpha_0=a<\alpha,\qquad 7/8<\alpha<15/16.$$ There is no $\alpha$-invariant QSD. For every fixed starting state in the irreducible class, its conditional distribution given survival eventually gives vanishing mass to every finite subset of that class.*

</div>

## Construction

Let $S=\{o\}\cup\{C_n,E_n:n\ge1\}$, with $C_0=o$. Define a conservative stochastic matrix $R$ on $S$: $$\begin{array}{c|c|c}
\text{state}&\text{next state}&\text{probability}\\ \hline
o&C_n& p_n=7/(16\cdot 8^n)\\
o&E_1&15/16\\
C_n&C_{n-1}&1\\
E_n&o&q_n=4^{-n-2}\\
E_n&E_{n+1}&1-q_n
\end{array}$$ The root probabilities sum to one, and this chain is irreducible. Give $S$ probability weights $$\nu_o=1/3,\qquad \nu_{C_n}=\nu_{E_n}={1\over3n(n+1)}.$$ Their sum is one by telescoping. Set $c=1/4$ and define $$P_{ij}=c\,{\nu_j\over\nu_i}R_{ji}.$$ It follows that $\nu P=c\nu$. The row sums of $P$ are at most $3/4$: divided by $c$, the sums for the possible states are $$\begin{array}{c|c}
o&1/2+\sum_{n\ge1}q_n/[n(n+1)]<1\\
C_n&n/(n+2)+n(n+1)p_n<2\\
E_1&2\cdot15/16<2\\
E_n,\ n\ge2&(n+1)(1-q_{n-1})/(n-1)\le3.
\end{array}$$ For $C_n$ use $n(n+1)\le4^n$. The missing mass of each row is assigned to an absorbing state. Run this discrete chain at independent rate-one Poisson jump times. The killed generator on $S$ is $Q=P-I$, with transition kernel $$K(t)=e^{-t}\sum_{n\ge0}{t^nP^n\over n!}.$$ The chain is nonexplosive; all absorption rates are at least $1/4$, and the class $S$ is irreducible because the support of $P$ reverses the irreducible support of $R$. Since $\nu P=c\nu$, $$\nu K(t)=e^{-at}\nu,\quad a=1-c=3/4, \tag{1}$$ so $\nu$ is a QSD.

## Point-to-point decay

Let $F(z)=\mathbb E_o[z^{T_o^+};T_o^+<\infty]$ be the first-return generating function in the auxiliary chain $R$. Its two branches give $$F(z)=\sum_{n\ge1}p_nz^{n+1}
  +{15\over16}\sum_{n\ge1}q_n\prod_{j<n}(1-q_j)z^{n+1}.$$ In particular $F(2)\le7/24+15/128=157/384<1$. This function is analytic for $|z|<4$ and diverges as $z\uparrow4$, since $\prod_{j\ge1}(1-q_j)>0$. There is a unique $z_*\in(2,4)$ with $F(z_*)=1$.

Write the first-return mass at integer time $\ell$ as $f_\ell$. The sequence $z_*^\ell f_\ell$ is a probability law, with finite mean $\mu_*$ and period one (both times 2 and 3 have positive mass). By the ordinary arithmetic renewal theorem, $$z_*^n(R^n)_{oo}\longrightarrow1/\mu_*.$$ The weighted transpose satisfies $P^n_{ij}=c^n(\nu_j/\nu_i)(R^n)_{ji}$, by multiplication of kernels. With $N$ Poisson of mean $ct/z_*$, we therefore have $$K_{oo}(t)=e^{-(1-c/z_*)t}\mathbb E[z_*^N(R^N)_{oo}]
 \sim{1\over\mu_*}e^{-\alpha t},\qquad \alpha=1-c/z_*.$$ The expectation converges by boundedness of the convergent renewal sequence and $N\to\infty$ in probability. For any fixed $i,j$ and $s>0$, irreducibility and the semigroup property give $$K_{ij}(t+2s)\ge K_{io}(s)K_{oo}(t)K_{oj}(s),\quad
 K_{oo}(t+2s)\ge K_{oi}(s)K_{ij}(t)K_{jo}(s).$$ Thus $\alpha=1-1/(4z_*)\in(7/8,15/16)$ is indeed the common point-to-point decay rate, with $K_{ij}(t)=O(e^{-\alpha t})$ for each fixed pair.

## Absorption exponent

For the absorption time $T$, (1) implies $$\Pr_i(T>t)\le e^{-at}/\nu_i.$$ In the opposite direction, $(R^n)_{C_n,o}=1$ for every $n\ge1$. The weighted transpose and Poisson representation give $$\Pr_o(T>t)\ \ge\ e^{-t}\sum_{n\ge1}{(ct)^n\over n!\,n(n+1)}
 =e^{-at}\mathbb E\left[{\boldsymbol{1}_{\{N\ge1\}}\over N(N+1)}\right],$$ where now $N$ is Poisson of mean $ct$. Its probability of lying between $ct/2$ and $2ct$ tends to one, so this lower bound is at least $c_1t^{-2}e^{-at}$ for large $t$, with $c_1>0$. Every fixed state can reach $o$ in a fixed time with positive probability, so a lower bound of this order holds for each. The tail identity for exponential moments now gives $\alpha_0=a$, independently of the endpoint moment at $a$. Hence $\alpha_0<\alpha$. If a QSD had survival rate $\alpha$, its weight at $o$ would be positive by irreducibility; its survival probability would be at least that weight times the displayed lower bound, a contradiction.

## Uniqueness and escape

Let $w$ be any QSD. Its semigroup survival relation is $wK(t)=e^{-xt}w$ for some $x>0$; differentiating in $\ell^1$ is justified by boundedness of $P-I$. Thus $wP=(1-x)w$. Every coordinate of $w$ is positive, and $1-x>0$. Writing $h_i=w_i/\nu_i$, the eigenvector relation becomes $Rh=\rho h$ for $\rho=(1-x)/c>0$. On the countdown branch $h(C_n)=\rho^{-n}h(o)$. If $\rho<1$ these coordinates contradict $\sum\nu_i h_i=1$. If $\rho>1$, iteration on the escape branch gives $$h(E_1)=h(o)\sum_{j=1}^N \rho^{-j}q_j\prod_{i<j}(1-q_i)
 +\rho^{-N}\prod_{i\le N}(1-q_i)h(E_{N+1}).$$ The remainder vanishes as $N\to\infty$, since $h(E_n)\le3n(n+1)$. Hence $h(E_1)<h(o)$, as also $h(C_n)<h(o)$. The root equation would imply $\rho h(o)<h(o)$, a contradiction. Therefore $\rho=1$. All countdown heights then equal $h(o)$; the root equation forces $h(E_1)=h(o)$, and subsequently the escape recurrence gives constant $h$ throughout $S$. Normalization implies $w=\nu$. This proves uniqueness.

Lastly the bounds for the transition kernel and survival give $K_{ij}(t)/\Pr_i(T>t)=O(t^2 e^{-(\alpha-a)t})\to0$ for each fixed pair $i,j$, which proves the finite-set escape.

## Relation to prior work

The source credits Jacka and Roberts with an earlier example of $\alpha_0<\alpha$ in the absence of QSDs, and records positive results under additional hypotheses such as birth–death or asymptotic remoteness conditions. Neither applies here. Weighted-transpose and convergence-norm methods, and ordinary renewal theory, are classical. The new element is the explicit light-return/heavy-countdown construction producing a unique QSD even below the point-decay parameter. A separate 2012 question about QSD uniqueness under bounded mean absorption time is not claimed; earlier independent-killing shifts of birth–death processes already give counterexamples. Targeted searches did not locate an exact later answer to Conjecture 10; this is not a claim of absolute priority.

## AI Usage

OpenAI Dot developed the explicit chain, proved the decay and uniqueness assertions, checked the original source and investigated prior work, with an AI research agent.

## AI Reviewers

A separate root agent independently checked the original conjecture, row ratios, QSD identity, first-return calculation, tilted renewal and Poisson mixing, survival bounds, and positive-eigenfunction uniqueness. This is AI review, not human peer review or formal verification.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-VDP2013" class="csl-entry">

Doorn, Erik A. van, and Philip K. Pollett. 2013. “Quasi-Stationary Distributions for Discrete-State Models.” *European Journal of Operational Research* 230 (1): 1–14. <https://doi.org/10.1016/j.ejor.2013.01.032>.

</div>

</div>
