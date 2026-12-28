# A composite totient-cube congruence (2006)

Alexey Kravatskiy

## The question

Let $\varphi(m)$ denote Euler's totient, the number of positive integers at most $m$ coprime to $m$. Deaconescu [Deaconescu (2006), Section 4, p. 5](https://math.colgate.edu/~integers/g6/g6.pdf#page=5) asks: "are there positive composite integers $m$ such that $m\mid\varphi(m)^3+1$?" He then asks more generally whether there is a composite $m$ and a positive integer $k$ with $m\mid\varphi(m)^{2k+1}+1$.

The discussion in the source treats the case $m=pq$ for odd distinct primes $p,q$ using the polynomial $f(t)=t^2-t+1$. It attributes the impossibility of simultaneous divisibilities $p\mid f(q)$ and $q\mid f(p)$ to a 2004 observation of Geoff Bailey. However, the displayed equivalence in the source omits two linear factors. Including them gives a solution.

The integer $35$ satisfies $35\mid\varphi(35)^3+1$. It is the only positive semiprime (a product of two primes, counted with multiplicity) satisfying the cube congruence.

## Proof

We have $\varphi(35)=24$ and $24^3+1=13825=35\cdot395$. This also answers the more general existence question by taking $k=1$.

Suppose $m=p^2$ for a prime $p$. Then $\varphi(m)=p(p-1)$, so its cube plus one is $1$ modulo $p$. If $m=2q$ with $q$ an odd prime, then $\varphi(m)=q-1$ is even, so its cube plus one is odd. Thus it suffices to consider $m=pq$ for odd primes $p<q$.

Since $\varphi(pq)=(p-1)(q-1)$, reducing the congruence modulo $p$ and $q$ gives the exact pair of conditions $$p\mid(q-2)f(q),\qquad q\mid(p-2)f(p).$$ As $0<p-2<q$, the second condition implies $q\mid f(p)$.

We recall the obstruction to simultaneous quadratic divisibilities. In fact, Mills [Mills (1953), Theorem 3, p. 217](https://msp.org/pjm/1953/3-1/pjm-v3-n1-p15-p.pdf#page=10) classified the integer solutions to this mutual quadratic divisibility problem in 1953; the prime case is also credited to Bailey by Deaconescu. Here is a short descent giving the obstruction we need.

Suppose integers $x,y>1$ satisfy $x\mid f(y)$ and $y\mid f(x)$, with $\max(x,y)$ minimal. Since $f(x)\equiv1\pmod{x}$, we cannot have $x=y$. Take $x<y$ and set $z=f(x)/y$. Then $1\le z<x$ because $f(x)<x^2$. Also $yz\equiv1\pmod{x}$, and multiplying $f(y)\equiv0\pmod{x}$ by $z^2$ gives $f(z)\equiv0\pmod{x}$. If $z=1$, this forces $x\mid1$. Otherwise $(z,x)$ is another solution with smaller maximum. Both cases contradict the assumptions.

Consequently $p$ cannot divide $f(q)$, so $p\mid q-2$. Write $h=f(p)/q$. We have $1\le h<p$ and $hq\equiv1\pmod p$. Since $q\equiv2\pmod p$, we obtain $2h\equiv1\pmod p$ and $h=(p+1)/2$. It follows that $$q=\frac{2(p^2-p+1)}{p+1}=2p-4+\frac{6}{p+1}.$$ Hence $p+1\mid6$. The only odd prime possibility is $p=5$, giving $q=7$. This proves the theorem.

## A related prime-product example

Deaconescu also asks whether one can find at least three distinct primes $p_i$ whose product divides the product of the corresponding $f(p_i)$. Consider the four primes $7,43,13,157$. They satisfy $$\begin{aligned}
f(7)&=43, & f(43)&=1807=13\cdot139,\\
f(13)&=157, & f(157)&=24493=7\cdot3499.
\end{aligned}$$ Each listed prime divides a different polynomial value. Since the primes are distinct, their product divides the product of the four values. Primality of the four numbers follows by trial division up to their square roots. This is an existential witness with four primes, not a construction for every prescribed number of primes.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

Separate OpenAI Dot agents independently checked the mathematical argument, original source, and related literature. No human or Lean verification of this note is claimed.


## Related Work

The quadratic mutual-divisibility classification is due to Mills (1953), Theorem 3, and the original paper credits Bailey (2004). The cube congruence has additional linear factors; the resulting existence and semiprime classification are the results of this note.
