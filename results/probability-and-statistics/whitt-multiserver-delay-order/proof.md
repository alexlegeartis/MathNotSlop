# Original question

In an $M/G/s$ queue with Poisson arrivals, $s$ identical servers, and first-come first-served discipline, let $W(G)$ be the equilibrium wait until service starts. For service laws $G'$ and $G''$, Whitt (Whitt 1983) proposed:

> “If $G'\le_{\mathrm{ic}}G''$ in an $M/G/s$ queue, then $W(G')\le_{\mathrm{st}}W(G'')$.” *[Whitt, Conjecture 1.1, p. 203 (1983)](https://www.columbia.edu/~ww2040/comparisonConjectures1983.pdf#page=1)*

Here $\le_{\mathrm{ic}}$ denotes increasing convex order and $\le_{\mathrm{st}}$ stochastic order. Ordinary convex order implies increasing convex order and equality of means. Whitt’s Section 2 explicitly notes that the leading light-traffic comparison is inconclusive at threshold zero when the service means agree.

# A two-server counterexample

Let $F$ give service times $2,5$ with probabilities $2/3,1/3$, and $G$ give service times $1,5$ with probabilities $1/2,1/2$. Both means are $3$. Replace a service of length $2$ by $1$ or $5$ with probabilities $3/4,1/4$, leaving length $5$ unchanged. This is a mean-preserving spread and yields exactly $G$.



**Theorem 1**. *In the equilibrium $M/G/2$ queue with the same Poisson rate $\lambda$ in both cases, $$\mathbb P(W(F)>0)-\mathbb P(W(G)>0)
 =\frac{167}{1296}\lambda^3+O(\lambda^4).$$ In particular the difference is positive for every $0<\lambda\le10^{-7}$.*



# The cubic probability of delay

For a positive service time $B\le b$ with mean $m$, let $R_1,R_2$ be independent stationary excess times, with density $\mathbb P(B>x)/m$ at $x\ge0$, independent of $B$. Define $J(B)=\mathbb E\min(B,|R_1-R_2|)$. We will show $$\label{eq:cubic}
 \mathbb P(W>0)=
 \frac{(\lambda m)^2}{2(1+\lambda m+(\lambda m)^2/2)}
 +\frac{\lambda^3m^2}{2}J(B)+O_b(\lambda^4).$$

#### Stationary comparison with a loss queue.

Use the same two-sided marked Poisson arrivals for the FIFO queue and the two-server loss queue, in which an arrival finding both servers busy is dropped. Dominate the total unfinished work of both systems by an $M/D/1$ queue of service time $b$. Each system adds at most $b$ work at an arrival and processes at rate at least one whenever its work is positive. The dominating queue has stationary regenerative workload for $\lambda b<1$. Its idle periods give a common empty time from which to construct the two stationary systems. By PASTA, the FIFO probability of waiting is its time-stationary probability of having both servers busy. The loss queue’s probability of having both servers busy is the insensitive Erlang loss probability, the first term in (1).

Start the comparison queues empty at time $-T$, with $T=4b$. They agree at time zero with their stationary versions if the dominating queue has been empty in that interval. Otherwise its busy period covering time zero has at least four customers. Write $\rho=\lambda b$, and let $K$ be the number of customers in an $M/D/1$ busy period. This has the total-progeny law of a Poisson-$\rho$ Galton–Watson process. By renewal reward, the stationary probability that time zero lies in a busy period with $K\ge4$ is at most $$\frac{b\,\mathbb E[K\mathbf1_{\{K\ge4\}}]}
             {1/\lambda+b\,\mathbb EK}
 \le\lambda b\,\mathbb E[K\mathbf1_{\{K\ge4\}}].$$ The Borel mass $e^{-\rho k}(\rho k)^{k-1}/k!$ and $k!\ge(k/e)^k$ give $\mathbb E[K\mathbf1_{\{K\ge4\}}]\le e^4\rho^3/(1-e\rho)$. For $\rho\le1/6$ this is at most $162\rho^3$. Thus the truncation error in the difference of the two both-busy probabilities is at most $324b^4\lambda^4$.

#### Exactly three arrivals.

In the truncated interval the two indicators agree when there are at most two arrivals. The probability of at least four is at most $(\lambda T)^4/24$. When there are exactly three, they can differ only if the third finds the first two in service. With residual times $r_1,r_2$ at that arrival, the loss queue drops the new customer, whereas the FIFO queue starts it when the first server frees. The FIFO queue then has both servers busy for an additional interval of length $\min(B,|r_1-r_2|)$, beginning $\min(r_1,r_2)$ after the third arrival. Its end is within $2b$ of the third arrival, and the two earlier arrivals are within $b$ before the third. Thus any contributing history fits inside the truncated interval. Boundary ties have probability zero in the arrival-time integrals.

The Poisson density of the three ordered times with no other arrivals in the interval is $e^{-\lambda T}\lambda^3$. Integrating over the third arrival’s age gives the additional interval length. The previous arrival ages are ordered, and symmetry gives half the unordered integral. For independent first service times $B_1,B_2$, changing their ages to residual times gives $$\mathbb E\int_0^{B_1}\int_0^{B_2}
    \min(B,|r_1-r_2|)\,dr_2\,dr_1=m^2J(B).$$ The three-arrival term is thus $e^{-\lambda T}\lambda^3m^2J(B)/2$. Replacing $e^{-\lambda T}$ by one costs at most $Tm^2b\,\lambda^4/2$. This proves (1). For the two laws in Theorem 1, $b=5,m=3$, and the three displayed error bounds add to less than $210000\lambda^4$ for each law.

#### Exact sign.

With $R_3$ another independent excess time, $$J(B)=m\mathbb P(R_3<|R_1-R_2|)
      =2m\mathbb P(R_1>R_2+R_3).$$ An excess time is uniform on $[0,a]$ given a size-biased service length $a$. For lengths $a,b,c$, the volume of $x>y+z$ in $[0,a]\times[0,b]\times[0,c]$ is $\tfrac16(a^3-(a-b)_+^3-(a-c)_+^3+(a-b-c)_+^3)$. The size-bias factors cancel the volume normalization. Hence if $B_1,B_2,B_3$ are iid services, $$J(B)=\frac{\mathbb E[
 B_1^3-(B_1-B_2)_+^3-(B_1-B_3)_+^3+(B_1-B_2-B_3)_+^3]}
 {3m^2}.$$ For $F$, after clearing the probability denominator $27$, the two contributions grouped by $B_1$ are $144,805$. For $G$, the denominator $8$ gives contributions $4,271$. Therefore $J(F)=949/729$ and $J(G)=275/216$. Subtracting (1) gives $167\lambda^3/1296$, with a remainder bounded in modulus by $420000\lambda^4$. This proves Theorem 1, including its explicit rate interval.

# Strict stop-loss inequalities do not restore the order

Whitt’s equation (2.6) suggests strengthening the hypothesis to strict stop-loss inequalities at every threshold. Fix a small common $\lambda$ from Theorem 1. Choose $t>0$ sufficiently close to zero that the reversal persists at $t$, and outside the at most countable atom set of $W(G)$. Replace $B_G$ by $B_G+\delta E$, where $E$ is independent unit exponential and $0<\delta\le1$. For every finite $x\ge0$, $$\mathbb E(B_G+\delta E-x)_+
      >\mathbb E(B_G-x)_+\ge\mathbb E(B_F-x)_+.$$ The first inequality is strict by the unbounded positive support of $E$, the second by the convex order.

Use common arrival and service marks and dominate all perturbed queues by a stationary $M/G/1$ with service $5+E$. It is stable at this rate. Its idle periods provide a common finite empty start before time zero. From that start there are finitely many arrivals, and the FIFO workload recursion is continuous in the service marks: it adds to the least workload, sorts, subtracts elapsed time, and takes positive parts. Thus the workload seen by the Palm arrival at zero converges almost surely to that for $G$ as $\delta\downarrow0$. At the continuity threshold $t$ the reversal persists for all sufficiently small $\delta>0$. This disproves the strict-hypothesis alternative as well.

# Related Work

Burman and Smith (Burman and Smith 1983) give the leading light-traffic delay probability and the conditional wait limit. Reiman and Simon (Reiman and Simon 1989) develop the general light-traffic derivative framework. The single-server increasing-convex-to-stochastic comparison is positive (Daley and Rolski 1984); earlier multiserver counterexamples with non-Poisson renewal inputs do not cover the question here (Whitt 1983). Bondi and Whitt (Bondi and Whitt 1986) consider variability effects in closed networks and means. Here the failure is for the delay probability in an open Poisson queue. No conclusion is claimed for Whitt’s Conjectures 1.2 and 1.3 about mean waits, or the Erlang-only special case of Conjecture 1.1.

# AI Usage

OpenAI Dot isolated the cubic delay term by coupling the FIFO and loss queues, found the two equal-mean service laws, evaluated the exact sign, and constructed the strict stop-loss perturbation.

# AI Reviewers

An independent OpenAI research agent checked the original hypotheses and strict fallback, the stationary error estimate, the exact coefficient and arithmetic, and the continuity argument under a common empty epoch.





Bondi, André B., and Ward Whitt. 1986. “The Influence of Service-Time Variability in a Closed Network of Queues.” *Performance Evaluation* 6 (3): 219–34. <https://doi.org/10.1016/0166-5316(86)90019-2>.





Burman, David Y., and Donald R. Smith. 1983. “A Light-Traffic Theorem for Multi-Server Queues.” *Mathematics of Operations Research* 8 (1): 15–25. <https://doi.org/10.1287/moor.8.1.15>.





Daley, D. J., and T. Rolski. 1984. “Some Comparability Results for Waiting Times in Single- and Many-Server Queues.” *Journal of Applied Probability* 21 (4): 887–900. <https://doi.org/10.2307/3213704>.





Reiman, Martin I., and Burton Simon. 1989. “Open Queueing Systems in Light Traffic.” *Mathematics of Operations Research* 14 (1): 26–59. <https://doi.org/10.1287/moor.14.1.26>.





Whitt, Ward. 1983. “Comparison Conjectures about the M/G/s Queue.” *Operations Research Letters* 2 (5): 203–9. <https://doi.org/10.1016/0167-6377(83)90026-3>.




