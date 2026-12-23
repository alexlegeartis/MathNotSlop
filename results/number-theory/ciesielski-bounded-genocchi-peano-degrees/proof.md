# Original problems

Ciesielski (Ciesielski 2018), p. 292, asks in Problem 3:

> Find the bounds for the numbers $D_b(n)$ better than those given in Proposition 6. *Ciesielski (2018), Problem 3, p. 292 (Ciesielski 2018).*

Problem 4 concerns $Z=\{n\ge2:D_b(n)=D(n)\}$ and asks, in particular, *is it finite? infinite?* Proposition 6 gives $D_b(n)\le\min\{2^n,n(n+1)\}$. We determine the asymptotic gap, not the exact set $Z$.



**Theorem 1**. *As $n\to\infty$, $$D_b(n)=\frac{2n}{1-e^{-2}}+
 \Theta\!\left(\frac{n\log\log n}{\log n}\right).$$ The correction is positive; $D_b(n)-D(n)$ has the same order, so $Z$ is finite.*





*Proof.* The source studies discontinuous rational functions $\prod_i x_i^{\alpha_i}/\sum_i x_i^{\beta_i}$ (value zero at the origin) whose restriction to every affine hyperplane is continuous. By Ciesielski’s Theorem 1, bounded examples have positive integers $\alpha_i$, distinct positive even $\beta_i=2d_i$, and $\sum_i\alpha_i/d_i=2$. Their degree is $2\max_i d_i$.

Set $\kappa=(1-e^{-2})^{-1}$. Martin’s Theorem 2 (Martin 2000) at the rational number $2$ supplies for every sufficiently large $n$ precisely $n$ distinct denominators with reciprocal sum $2$ and largest denominator at most $\kappa n+O(n\log\log n/\log n)$. Setting $\alpha_i=1$ gives the upper bound.

For a minimum-degree example put $M=\max_i d_i$. Then $n\le M\le\kappa n+o(n)$, so $M-n\le M/2$ for all large $n$. Put $y=8M/\log M$. For any prime $q>y$ appearing in a chosen denominator, let $J_q=\{i:q\mid d_i\}$, write $d_i=q w_i$ on this group, and let $\lambda_q=\operatorname{lcm}_{i\in J_q}w_i$. Since $q>\sqrt M$, the groups for distinct primes are disjoint, and $q$ divides neither $\lambda_q$ nor any denominator outside $J_q$. Clearing denominators in $\sum_i\alpha_i/d_i=2$ gives $$q\mid  \sum_{i\in J_q}\alpha_i\lambda_q/w_i .$$ This numerator is positive, so the contribution of the group to the sum is at least $1/\lambda_q$. The elementary Chebyshev bound $\operatorname{lcm}(1,\ldots,\lfloor u\rfloor)\le e^{2u}$ for large $u$, as used in Martin’s equation (14), gives $\lambda_q\le M^{1/4}$ for large $M$; bounded $u=M/q$ is covered since the corresponding lcm is bounded. Since the sum is $2$, at most $2M^{1/4}$ distinct primes above $y$ occur among the chosen denominators, and they account for altogether $O(M^{1/4}\log M)$ chosen integers.

In $[3M/4,M]$, the number of integers divisible by some prime above $y$ is $$\frac M4\sum_{y<q\le M}\frac1q+O(\pi(M)).$$ The prime multiples are disjoint, and rounding costs at most one per endpoint. By the reciprocal-prime estimate (also Martin’s Lemma 10), the sum is $\log(\log M/\log y)+O(1/\log M)
 =(\log\log M+O(1))/\log M$. Since $\pi(M)=O(M/\log M)$, this forces $\gg M\log\log M/\log M$ omissions from $[3M/4,M]$.

Pair the missing elements of $T=\{M-n+1,\ldots,M\}$ bijectively with the chosen denominators outside $T$. Each replacement increases the reciprocal sum; omitted integers from $[3M/4,M]$ cost at least $1/(M-n)-4/(3M)\ge2/(3M)$. Omissions imply $M>n$. Hence for some $c>0$, $$2\ge\sum_i\frac1{d_i}
 \ge \sum_{j=M-n+1}^M\frac1j+c\frac{\log\log M}{\log M}
 \ge \log\frac{M+1}{M-n+1}+c\frac{\log\log M}{\log M}.$$ It follows that $$M+1\ge
 \frac{n}{1-\exp(-2+c\log\log M/\log M)}
 \ge \kappa n + c'\frac{n\log\log n}{\log n}$$ for a constant $c'>0$ and all large $n$, using $M\asymp n$. This gives the lower bound. Finally, Ciesielski’s Theorem 2 gives $D(n)=2\kappa n+O(1)$, yielding the asserted gap and finiteness of $Z$. ◻



# Related work

Martin’s large-prime criterion is for ordinary Egyptian fractions. The weighted group budget here applies to every admissible numerator, beyond Ciesielski’s specific construction.

# AI Usage

OpenAI Dot derived the weighted prime-group estimate.

# AI Reviewers

An independent AI pass checked the exact questions, Martin’s theorem and both bounds.





Ciesielski, Krzysztof Chris. 2018. “Minimal Degrees of Genocchi–Peano Functions: Calculus Motivated Number Theoretical Estimates.” *Real Analysis Exchange* 43 (2): 281–92. <https://doi.org/10.14321/realanalexch.43.2.0281>.





Martin, Greg. 2000. “Denser Egyptian Fractions.” *Acta Arithmetica* 95 (3): 231–60. <https://doi.org/10.4064/aa-95-3-231-260>.




