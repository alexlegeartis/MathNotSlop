# The original conjecture and prior work

Write $X_{r:n}$ for the $r$th order statistic of $n$ iid observations, in increasing order. Balakrishnan and Selvitella (Balakrishnan and Selvitella 2017) characterized symmetry about zero via $X_{r:n}\overset d=-X_{n+1-r:n}$ for a single rank. Their Theorem 1.1 treats densities and finite discrete support. They conclude:

> *We conjecture the result to be true also for discrete distributions with infinite support and for singular continuous distributions.*

The qualitative extension follows at once from inversion of the ordinary order-statistic distribution function, a principle the authors themselves recall. The quantitative result below needs the fact that asymmetry at any cut reappears at its reflection. Write $d_K$ for the supremum distance of two distribution functions and set $$d=d_K(X,-X),\qquad D=d_K(X_{r:n},-X_{n+1-r:n}).$$



**Theorem 1**. *Let $k=\min(r,n+1-r)$ and $B(t)=\Pr(\operatorname{Bin}(n,t)\ge k)$. At fixed $d\in[0,1]$, the possible $D$ form exactly $[L(d),U(d)]$, where $$\begin{aligned}
 L(d)&=\min\{B(d), B((1+d)/2)-B((1-d)/2)\},\\
 U(d)&=\max_{0\le a\le(1-d)/2}\{B(a+d)-B(a)\}.
\end{aligned}$$ In particular $D=0$ if and only if $d=0$ for arbitrary real laws. Every attainable pair $(d,D)$ is realized on $\{-1,0,1\}$.*





*Proof.* Reflection leaves $d_K$ invariant: left limits of CDFs determine the same supremum. Hence replacing $r$ by $n+1-r$ leaves $D$ unchanged, and we take $r=k$. Write $F(x)=\Pr(X\le x)$ and $G(x)=1-F((-x)-)$. Counting successes gives the exact CDF $B(F(x))$ of $X_{k:n}$ even with ties. Thus $D=\sup_x|B(F(x))-B(G(x))|$. Strict increase of $B$ gives the qualitative conclusion.

Each cut contributes the $B'$-mass of an interval $I$ with endpoints $F(x),G(x)$. Its reflected interval $1-I$ also contributes, this time in the left limit at $-x$. Both masses are bounded by $D$. Write $h=B'$, proportional to $t^{k-1}(1-t)^{n-k}$. For $t\le1/2$, $h(t)\ge h(1-t)$; hence of the mirrored pair, the interval whose midpoint is on the left has at least as much mass (cancel their overlap). Its mass at length $e$ and origin $a$ is $W(a,e)=B(a+e)-B(a)$, $0\le a\le(1-e)/2$. For fixed $e$, $W$ is unimodal in $a$: the sign of its derivative is that of $h(a+e)-h(a)$, and $h(a+e)/h(a)$ is nonincreasing by log-concavity. The constant-density exception poses no difficulty. Its minimum is the smaller endpoint value $L(e)$. Taking cuts with $e\to d$ gives $D\ge L(d)$. For the reverse bound, any cut interval of length $e\le d$ extends to a length-$d$ interval in $[0,1]$; after reflection if necessary, the latter has mass at most $U(d)$.

Give $-1,0,1$ respective probabilities $a+d,1-2a-d,a$. The only nonzero cut discrepancies correspond to the interval $[a,a+d]$ and its reflection, so $D=W(a,d)$. Continuity in $a$ fills the interval from minimum to maximum. ◻



#### Small discrepancies.

For $k\ge2$, $L(d)\sim\binom nk d^k$ as $d\downarrow0$, since the centered interval has mass asymptotically $h(1/2)d$. For $k=1$ the minimum is the centered interval and $L(d)\sim n2^{1-n}d$. Thus the sharp inverse Hölder exponent is $1/k$, and the extreme ranks have a Lipschitz inverse.

# AI Usage

OpenAI Dot applied order-statistic inversion, derived the sharp reflected-interval bounds and their three-point witnesses, and drafted this note.

# AI Reviewers

A separate AI reasoning pass checked left limits at atoms, the beta-density comparison, and attainability. No human or formal verification is claimed.





Balakrishnan, Narayanaswamy, and Alessandro Selvitella. 2017. “Symmetry of a Distribution via Symmetry of Order Statistics.” *Statistics & Probability Letters* 129: 367–72. <https://doi.org/10.1016/j.spl.2017.06.023>.




