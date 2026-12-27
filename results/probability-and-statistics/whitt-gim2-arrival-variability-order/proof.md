# More variable arrivals can reduce delay in GI/M/2 (1983)

Original source: [Whitt (1983), p. 205, Conjecture 1.4](https://www.columbia.edu/~ww2040/comparisonConjectures1983.pdf#page=3). [PDF](note.pdf).

## Original problem and result

In 1983, Whitt assumed interarrival times $u',u''$ with $-u'\le_{\rm ic}-u''$ and exponential service rates $\mu'\ge\mu''$, and conjectured $W'\le_{\rm st}W''$ for the stationary waiting times in the two GI/M/s systems. Here $\le_{\rm ic}$ denotes increasing-convex order. The weaker increasing-convex comparison of waiting times was already known, attributed in the source to Daley and Rolski.

Write ${\rm ExpMean}(a)$ for an exponential law of mean $a$.

> “Under the assumptions above, $W'\le_{\rm st}W''$ in two GI/M/s systems.”

**Theorem 1**. *Take two FCFS GI/M/2 queues, with rate-one independent exponential service at each server and respective independent renewal input laws $$A={99\over100}{\rm ExpMean}(3/10)+{1\over100}{\rm ExpMean}(100),$$ $$B={99\over200}{\rm ExpMean}(3/100)+{99\over200}{\rm ExpMean}(57/100)
   +{1\over100}{\rm ExpMean}(100).$$ Their interarrival means equal $1297/1000$ and $A\le_{\rm cx}B$, where $\le_{\rm cx}$ is convex order. Yet their stationary waiting times satisfy $$\Pr(W_A>0)>0.9674>0.967>\Pr(W_B>0).$$ The two unconditional waiting-time tails have exactly one positive crossing. In particular Whitt’s Conjecture 1.4 is false.*



## Arrival-epoch stationary law

For an interarrival time $T>0$, let $L(z)=\mathbb E e^{-zT}$. If $\mathbb ET>1/2$, the function $f(s)=L(2(1-s))-s$ is strictly convex, with $f(0)>0,\ f(1)=0,\ f'(1)>0$. There is a unique interior zero $\sigma$, and $r=2(1-\sigma)$. Let $a=L(1)$. We use the case $\sigma>1/2$, so $r<1$.

Write $N$ for the stationary number present immediately before an arrival. Between successive arrivals the number follows a pure-death chain at rate two when the population is at least two, and rate one at population one. Seek a probability law $$\pi_0=1-H,\qquad \pi_j=H(1-\sigma)\sigma^{j-1}\quad(j\ge1).$$ For $j\ge2$ its incoming mass is $$\begin{aligned}
 \sum_{i\ge j-1}H(1-\sigma)\sigma^{i-1}
 \mathbb{E}\left[e^{-2T}{(2T)^{i+1-j}\over(i+1-j)!}\right]
 &=H(1-\sigma)\sigma^{j-2}L(r)\\
 &=H(1-\sigma)\sigma^{j-1}.
\end{aligned}$$ For state one, the mass from $i=0$ is $(1-H)a$. Conditional on $i\ge1$, the population after arrival takes an exponential time of rate $r$ to reach state one: this is a geometric mixture of Erlang laws of rate two. The next departure takes an independent rate-one exponential time. The probability of ending the interarrival in state one from this mixture is consequently $$b=\mathbb E\int_0^T r e^{-ru}e^{-(T-u)}\,du
 ={r(a-\sigma)\over r-1}.$$ Thus state-one balance reads $H(1-\sigma)=(1-H)a+Hb$, giving $$H={a(2\sigma-1)\over a+\sigma-1},\qquad
  D=\sigma H={\sigma a(2\sigma-1)\over a+\sigma-1}. \tag{1}$$ State-zero balance follows from conservation of probability. For the two inputs in the theorem the bounds below guarantee $0<D<\sigma$, hence $0<H<1$, so this is a normalized invariant law. Both arrival-epoch chains are irreducible and thus positive recurrent with these stationary laws. An arrival waits precisely when $N\ge2$, of probability $D$. Conditional on this event, $N-1$ is shifted geometric with parameter $1-\sigma$, and its wait is the sum of that many independent rate-two exponentials. Hence $$\Pr(W>x)=D e^{-r x}\quad(x\ge0). \tag{2}$$

## Exact certificate

To couple the two interarrivals, keep the long mixture component unchanged. In the short component, multiply an exponential time of mean $3/10$ by an independent factor $1/10$ or $19/10$, each with probability $1/2$. The conditional expectation of the resulting value given the original time and branch is the original value. This proves $A\le_{\rm cx}B$, hence also $-A\le_{\rm ic}-B$, with identical service rates. Both means exceed $1/2$, as required for stability.

The Laplace transforms used in (1) are $$\begin{aligned}
 L_A(z)&={99\over100(1+3z/10)}+{1\over100(1+100z)},\\
 L_B(z)&={99\over200(1+3z/100)}+{99\over200(1+57z/100)}\\
 &\quad+{1\over100(1+100z)}.
\end{aligned}$$ At $z=1$ they give $a_A=100003/131300$ and $a_B=130003171/163327100$. Exact substitution into $f$ gives the signs in the table; all finite decimals in it denote rationals. $$\begin{array}{c|cc|cc|cc}
 &l&h&\operatorname{sgn} f(l)&\operatorname{sgn} f(h)
  &D_{\rm low}&D_{\rm high}\\ \hline
 A&.980773&.980774&+&-&.9674804&.9674848\\
 B&.981073&.981074&+&-&.9669263&.9669307
\end{array}$$ In each case $l<\sigma<h$. On this interval the numerator and denominator of (1) are positive and increasing in $\sigma$. The last two columns follow by cross multiplication from $${a l(2l-1)\over a+h-1}<D<
 {a h(2h-1)\over a+l-1}.$$ Thus $D_A>D_B$, with strict separation as claimed; (2) also gives the reverse stochastic comparison of positive conditional waits, since $\sigma_A<\sigma_B$. Their unconditional tails cross once at $\log(D_A/D_B)/(r_A-r_B)>0$, proving the theorem. A short exact rational replay is provided with the note.

## Related Work

The classical GI/M/s geometry of the stationary queue and the exponential positive waiting tail are not new; the above calculation makes the particular counterexample self-contained. Daley and Rolski established weaker increasing-convex comparisons, which are consistent with the tail crossing. This note addresses arrival variability in Conjecture 1.4, not the original paper’s separate service-variability questions. Targeted searches of the original source and subsequent queue-comparison literature and the 88,129-entry Left to Solve export did not locate an exact prior refutation of Conjecture 1.4; this is not an assertion of absolute priority.

## AI Usage

OpenAI Dot developed the explicit counterexample, derived the stationary law, verified the rational inequalities, and investigated the exact source and prior work. The research used an AI research agent.

## AI Reviewers

A separate root agent independently checked the original hypotheses, convex-order coupling, stationarity and waiting-law derivation, and replayed the rational root and delay-probability bounds using exact arithmetic. This was an AI review, not human peer review or formal verification.
