# Proof summary

Let $X,Y$ be independent stationary copies of a finite reversible continuous-time chain with stationary law $\pi$, and let $Z$ be an independent stationary point held fixed. Write $M=\inf\{s:X_s=Y_s\}$ and $H=\inf\{s:X_s=Z\text{ or }Y_s=Z\}$. We prove $\mathbb P(M\le H)\ge 1/192$.

First assume irreducibility. Put $G_x(t)=\int_0^t p_s(x,x)\,ds$, where $p_s$ is the transition semigroup, $a_x(t)=\pi(x)/G_x(t)$, $r_x(t)=ta_x(t)$, and $S(t)=\sum_x\pi(x)r_x(t)$. By reversibility the diagonal return probabilities are nonincreasing in time; at zero $p_0(x,x)=1$ and at infinity $p_s(x,x)\to\pi(x)$. Thus $S(t)$ is continuous from $\sum_x\pi(x)^2$ to 1. If its initial value is at least $1/48$, the initial collision event alone suffices. Otherwise fix $t$ such that $S(t)=1/48$ and suppress $t$ in the weights.

Define $B=\{z:r_z\le1/12\}$; then $\pi(B)\ge3/4$. For a single chain starting at any $x$, let $\tau_z$ denote its first visit to $z$. By the strong Markov property at $\tau_z$, for $0\le s\le t$,
\[
\mathbb{P}_x(\tau_z\le s)G_z\le\int_0^{s+t}p_v(x,z)\,dv.
\]
Multiplying by $\pi(z)$, summing over $B$, and using $a_z\le1/(12t)$ there yields
\[
\sum_{z\in B}\pi(z)\mathbb{P}_x(\tau_z\le s)\le (1+s/t)/12.
\]
For two chains started at any common $x$, the probability that $Z\in B$ and neither visits $Z$ through $s$ is consequently at least $3/4-(1+s/t)/6$.

Consider the weighted occupation
\[
J=\int_0^t\mathbf{1}_{\{X_s=Y_s\}}\,a_{X_s}/\pi(X_s)\,ds.
\]
Stationarity and independence give $\mathbb E J=t\sum_x\pi(x)a_x=1/48$. Detailed balance makes $K_u(x,y)=\pi(x)p_u(x,y)^2/\pi(y)$ symmetric and its row sum is $p_{2u}(x,x)$. The product of occupation integrands at times separated by $u$ has expectation $\sum_{x,y}a_xa_yK_u(x,y)\le\sum_x a_x^2p_{2u}(x,x)$ by symmetry and $2a_xa_y\le a_x^2+a_y^2$. Therefore
\[
\mathbb EJ^2\le t\sum_xa_x^2\int_0^{2t}(1-v/(2t))p_v(x,x)\,dv
\le t\sum_xa_x^2 G_x=\mathbb EJ.
\]
The second inequality holds because the triangular weight and the indicator of $[0,t]$ have the same area, and the diagonal probabilities are nonincreasing.

Let $A=\{M\le H\}$. Conditional on $X_s=Y_s=x$, reversibility gives the past paths of the two stationary chains the laws of independent paths started at $x$ and run for duration $s$, reversed in time. Thus the probability that neither has yet hit $Z$ and $Z\in B$ is at least $3/4-(1+s/t)/6$. Their meeting at $s$ on this event implies $A$. Integrating this bound against the occupation weights and the probability $\pi(x)^2$ of the collision at $x$, the average of $3/4-(1+s/t)/6$ over $s\in[0,t]$ is $1/2$. Consequently $\mathbb E[J\mathbf1_A]\ge \mathbb EJ/2$. Cauchy–Schwarz gives $\mathbb P(A)\ge(\mathbb E[J\mathbf1_A])^2/\mathbb EJ^2\ge1/192$.

For arbitrary finite reversible stationary chains, reduce to the support of $\pi$, add independent refresh jumps to $\pi$ at rate $\delta$ to each moving chain, and apply the irreducible result. Coupling the original and perturbed chains with no refresh before a fixed time $T$ yields $e^{-2\delta T}\mathbb P(H<M,H\le T)\le1-1/192$. Sending $\delta\downarrow0$ then $T\uparrow\infty$ proves the assertion. Conditional on $X,Y$, the probability that $Z$ lies in their visited-state union strictly before $M$ is its $\pi$-mass, exactly $\mathbb P(H<M\mid X,Y)$. The expected union mass is at most $1-1/192<1-1/384$, proving the equivalent OP 2.2.

The 2015 source itself uses a collision-occupation and path-reversal method for transitive chains. The local return-normalized second moment and synchronized avoidance bound above avoid transitivity. Shmalo (2026) establishes the stronger bound on three or four states; our uniform result for arbitrary finite state spaces settles only the explicitly posed qualitative problem.
