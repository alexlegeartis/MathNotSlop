# Two counterexamples to Gupta and Osogami’s Markov–Krein conjecture (2011)

Written by Alexey Kravatskiy. Research led by OpenAI Dot.

## Original question

In the FCFS \(M/G/K\) queue, arrivals are Poisson and service times are independent with a common law. Let \(W_l(m)\) and \(W_h(m)\) be the infimum and supremum of the mean stationary wait over service laws sharing the first \(n\) moments \(m=(1,m_1,\ldots,m_n)\). Gupta and Osogami write \(D(m)\) for the lower principal representation of an odd-order moment vector, and \(D^*(m)\) for the even-order lower principal representation, which includes an atom at zero.

> Case 1: \(n\) odd, (ii) \(W_l(m)=\mathbb E[W_{M/D(m)/K}]\).  
> Case 2: \(n\) even, (i) \(W_h(m)=\mathbb E[W_{M/D^*(m)/K}]\).
>
> [Gupta and Osogami, Conjecture 1, §3.1, p. 345 (2011)](https://doi.org/10.1007/s11134-011-9248-8).

## Counterexamples and moment identities

Write \(w_\lambda(\rho)\) for the stationary mean wait in \(M/G/2\) at arrival rate \(\lambda\) under service law \(\rho\), and \(\delta_s\) for unit mass at \(s\). Define
\[
\begin{aligned}
\mu_4&=(\delta_0+10\delta_3+9\delta_5)/20,&
\nu_4&=(3\delta_1+15\delta_4+2\delta_6)/20,\\
\mu_5&=(6\delta_2+20\delta_4+6\delta_6)/32,&
\nu_5&=(\delta_1+15\delta_3+15\delta_5+\delta_7)/32.
\end{aligned}
\]
The laws in row \(n\) agree in moments through degree \(n\), and \(\mu_n\) is the corresponding lower principal representation. For \(0<\lambda\leq10^{-10}\),
\[
w_\lambda(\nu_4)>w_\lambda(\mu_4),
\qquad w_\lambda(\nu_5)<w_\lambda(\mu_5).
\]
Thus both prescribed extremal values fail. This does not identify the true extrema.

In the first row the moment numerators over \(20\) are \(20,75,315,1395,6435\) in degrees \(0,\ldots,4\). In the second row, \(32(\nu_5-\mu_5)\) is the sixth forward-difference row on \(1,\ldots,7\), so it annihilates every polynomial of degree at most five.

For any \(B>7\), the lower principal representation on \([0,B]\) has two interior nodes and zero for \(n=4\), and three interior nodes for \(n=5\). The moment points are interior: a nonzero polynomial nonnegative on \([0,B]\) and vanishing at every node of \(\mu_4\) has degree at least five, and one vanishing at every node of \(\mu_5\) has degree at least six (interior roots are at least double). The lower-principal support conditions therefore identify \(\mu_4,\mu_5\) as in §2 of the cited paper, independently of \(B\). Both competing laws are strictly positive.

Let \(H_\rho(t)=\mathbb E_\rho(S-t)_+\) and \(J_\rho=\int_0^\infty H_\rho(t)^2\,dt\). The atom-pair kernel is
\[
\int_0^\infty(a-t)_+(b-t)_+\,dt=abr-\tfrac12(a+b)r^2+\tfrac13r^3,\quad r=\min(a,b).
\]
Weighting by the atom probabilities gives \(J_{\mu_4}=1503/80\), \(J_{\nu_4}=753/40\), \(J_{\mu_5}=1057/48\), and \(J_{\nu_5}=8453/384\). The differences \(J_{\nu_n}-J_{\mu_n}\) are \(3/80\) and \(-1/128\).

## From light traffic to positive rates

Suppose service times lie in \([0,B]\) and \(\lambda B<1\). Place a tagged arrival at 0; its strict past is an unchanged marked Poisson process. Couple a stationary \(M/D/1\) queue to the same arrivals with deterministic service \(B\). The total unfinished processing in the \(M/G/2\) queue is dominated by the single-server workload: it has jumps of size at most \(B\) and loses work at rate at least one when nonempty.

Index strict-past arrival ages by \(0<u_1<u_2<\cdots\). The stationary dominating workload is the maximum of \(0\) and \(mB-u_m\) over \(m\geq1\), by the reflected net-input construction. Let \(M\) attain this maximum, taking \(M=0\) if empty; \(M<\infty\) because \(u_m/m\to1/\lambda>B\). If \(M=m>0\), the single server was empty immediately before the arrival of age \(u_m\): every earlier candidate gives \((j-m)B-(u_j-u_m)\leq0\) for \(j>m\). Both queues start empty at that instant. Every arrival of age smaller than \(B\) is among the \(m\) arrivals since then, because otherwise the same inequality fails; for \(M=0\), no arrival has age less than \(B\). Therefore
\[
\mathbb P(M=m)\leq\mathbb P(\operatorname{Poi}(\lambda m B)\geq m)\leq(e\lambda B)^m,\qquad m\geq1,
\]
by the Poisson factorial moment and \(m!\geq(m/e)^m\).

Let \(V\) sum \(\min((S-u)_+,(S'-v)_+)\) over unordered pairs of arrivals of ages \(u,v<B\), where \(S,S'\) are their independent marks. On \(M\leq2\) all earlier jobs start on arrival, so the tagged wait \(W\) equals \(V\). On \(M=m\geq3\), \(W\leq Bm\) and \(V\leq B\binom m2\). Independence and the second Poisson factorial moment measure give
\[
\mathbb EV=\frac{\lambda^2}{2}\int_0^\infty
\left(\int_0^B\mathbb P(S>t+u)\,du\right)^2 dt=\frac{\lambda^2}{2}J_\rho.
\]
It follows that \(|w_\lambda(\rho)-\lambda^2 J_\rho/2|\leq B\sum_{m\geq3}m^2(e\lambda B)^m\). For \(B=7\) and \(21\lambda\leq1/2\), this is at most \(252(21\lambda)^3\), since \(\sum_{k\ge0}(k+3)^2 2^{-k}=36\). For \(0<\lambda\leq10^{-10}\), the sum of errors for either pair is strictly less than \(\lambda^2/256\), the smaller absolute leading difference. The signs prove both claims.

## Related Work

[Burman and Smith (1983)](https://doi.org/10.1287/moor.8.1.15) gave the light-traffic residual-life formula for phase-type service. Gupta and Osogami use that formula to study two and three moments in §3.2 of their paper. Their [extended 2011 report, §3](https://www.varungupta.info/papers/CMU-CS-11-109.pdf#page=7) treats higher orders for the completely monotone service class and notes complications with fractional moments. The counterexamples here concern integer moment constraints and ordinary discrete service laws. They hold in the exact stationary queue by the explicit light-traffic error bound. They do not address the completely monotone class or characterize the true constrained extrema. [Chen and Whitt (2020)](https://doi.org/10.1016/j.orl.2020.09.004) study the decay rate of the waiting-time tail, not its mean. The [December 2026 two-moment counterexamples](https://www.evidencepress.org/releases/worst-case-queueing-delay-two-moments/) treat a different single-server arrival-law problem.

## AI Usage

OpenAI Dot constructed the moment-matched examples from signed divided differences and developed the finite-rate estimate using a dominating deterministic-service queue.

## AI Reviewers

An independent OpenAI research agent checked the original clauses, the principal representations, the exact arithmetic, and the stationary queue comparison.
