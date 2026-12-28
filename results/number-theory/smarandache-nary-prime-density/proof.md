# Prime density in the Smarandache n-ary sieve (1993)

Alexey Kravatskiy

## The question

In Problem 97 of his 1993 collection [Smarandache (1993), p. 89](https://fs.unm.edu/OPNS.pdf), repeated as item 24 of [Smarandache (2000)](https://arxiv.org/abs/math/0010125), Smarandache defined the $n$-ary sieve for every integer $n\ge2$ and conjectured that infinitely many primes and infinitely many nonprimes survive. The composite-infinitude clause was proved by Le [Le (1999)](https://fs.unm.edu/SN/SNarySieve.pdf) and also addressed by Yuan [Yuan (2005)](https://fs.unm.edu/ScientiaMagna1.pdf). The binary case of prime infinitude was established in a formal proof in November 2026 [Left to Solve (2026)](https://github.com/lefttosolve2/open-math-agents/pull/80871). We establish the general prime clause with an asymptotic formula.

**Theorem.** Fix an integer $b\ge2$. Let $S_0=\{1,2,\ldots\}$, and let $S_k$ be the increasing sequence obtained from $S_{k-1}$ by deleting terms of ranks $b^k,2b^k,\ldots$, starting from rank one at each stage. Let $S=\bigcap_{k\ge0}S_k$. Then $$\#\{p\le X:p\text{ prime},\ p\in S\}\sim
\frac{X}{\log X}\prod_{k=2}^{\infty}(1-b^{-k}).$$ In particular, $S$ contains infinitely many primes. Moreover, its natural density among the positive integers is $\prod_{k=1}^{\infty}(1-b^{-k})>0$.

## Proof

Set $P_0=C_0=1$ and, for $k\ge1$, set $$P_k=b^{k(k+1)/2},\qquad C_k=\prod_{i=1}^k(b^i-1).$$ We show by induction that $S_k$ is periodic modulo $P_k$, with $C_k$ surviving residue classes. This is immediate for $k=0$. Suppose the claim holds at stage $k-1$. For a surviving representative $r\in[1,P_{k-1}]$, the rank of $r+tP_{k-1}$ in $S_{k-1}$ is the rank of $r$ plus $tC_{k-1}$, for all integers $t\ge0$. Since $\gcd(C_{k-1},b)=1$, precisely one value of $t$ modulo $b^k$ makes this rank divisible by $b^k$. Thus exactly $b^k-1$ of the $b^k$ lifts of this class survive modulo $P_k=P_{k-1}b^k$. This proves the asserted periodicity and count.

Stage one removes the multiples of $b$, leaving every reduced residue class modulo $b$ (as well as some nonreduced classes when $b$ is composite). A residue class is called reduced when its elements are coprime to the modulus. For $k\ge2$, all lifts of a class modulo $P_{k-1}$ preserve its coprimality to $b$. Hence the proportion of reduced classes modulo $P_k$ surviving stage $k$ equals $$\theta_k=\prod_{i=2}^k(1-b^{-i}).$$ The fraction of reduced classes deleted exactly at stage $k\ge2$ is $\theta_{k-1}b^{-k}\le b^{-k}$. The prime number theorem in fixed arithmetic progressions therefore gives, for every fixed integer $K_0\ge1$, $$\#\{p\le X:p\in S_{K_0}\}\sim \theta_{K_0}\frac{X}{\log X}.$$ Throughout the prime comparison, we may omit the finitely many primes dividing $b$.

To estimate the primes removed after stage $K_0$, take $$K(X)=\left\lceil\frac{2\log\log X}{\log b}\right\rceil.$$ For fixed $b$ and sufficiently large $X$, we have $P_{K(X)}=\exp(O_b((\log\log X)^2))\le\sqrt X$. The Brun--Titchmarsh inequality [Montgomery and Vaughan (1973)](https://doi.org/10.1112/S0025579300004708) asserts that for $q<X$ and $\gcd(a,q)=1$, $$\pi(X;q,a)\le\frac{2X}{\varphi(q)\log(X/q)},$$ where $\pi(X;q,a)$ counts primes $p\le X$ congruent to $a$ modulo $q$, and $\varphi$ is Euler's totient function. Apply it to the reduced classes deleted at stage $k$, where $K_0<k\le K(X)$, with modulus $P_k\le\sqrt X$. Their fraction is at most $b^{-k}$, so the number of primes removed at that stage is at most $$\frac{4X}{\log X}\,b^{-k}.$$

For $k>K(X)$, at most $\lfloor X/b^k\rfloor$ integers up to $X$ can be removed, since the rank of any such integer in $S_{k-1}$ is at most $X$. Summing over these stages gives $O_b(X/(\log X)^2)$ deletions, negligible on the prime-counting scale. Consequently, the limsup of the survivor-prime count divided by $X/\log X$ is at most $\theta_{K_0}$, and its liminf is at least $$\theta_{K_0}-4\sum_{k>K_0}b^{-k}.$$ Let $K_0$ tend to infinity. Both bounds converge to $\prod_{k\ge2}(1-b^{-k})$, which is positive by convergence of $\sum_{k\ge2}b^{-k}$.

For the ordinary integer density, fixed-stage periodicity gives density $C_{K_0}/P_{K_0}=\prod_{i=1}^{K_0}(1-b^{-i})$. The number of deletions after $K_0$ up to $X$ is at most $X\sum_{k>K_0}b^{-k}$. Taking limits as above proves the asserted density. As primes have density zero, the known infinitude of composite survivors also follows.

## Related work and scope

The binary proof [Left to Solve (2026)](https://github.com/lefttosolve2/open-math-agents/pull/80871) already uses the periodicity of ranks to establish prime infinitude. Our result does not claim that binary infinitude or composite infinitude is new. The general prime asymptotic follows by combining the all-base residue calculation with uniform upper bounds for the intermediate-stage prime deletions. No earlier statement of the all-base result or of the exact prime density was located in the inspected literature.

## AI Usage

OpenAI Dot developed the argument and prepared the note.

## AI Reviewers

A separate OpenAI Dot agent independently checked the mathematical proof, original source, and related literature. No human or Lean verification of this note is claimed.
