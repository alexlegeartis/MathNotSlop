# Original question

For positive numbers $x_i$ and positive weights $p_i$ summing to one, write $$d_k=\sum_{i=1}^n p_i x_i^k-\left(\sum_{i=1}^n p_i x_i\right)^k.$$ Simić’s Question 2 asks for a uniform bound $d_{m-1}d_{m+1}\leq C_{m,n}d_m^2$ for fixed $m,n\geq2$, independent of the positive numbers and weights (Simić 2009, 39).

> Is there a constant $C_{m,n}$ such that $d_{m-1}^{(n)}d_{m+1}^{(n)}\le C_{m,n}(d_m^{(n)})^2$, for each $m,n\ge2$, independently of sequences $\tilde p_n,\tilde x_n\in S_+$? *[Simić, Question 2, p. 39](https://doiserbia.nb.rs/ft.aspx?id=0350-13020900035S#page=5) (Simić 2009)*

The same paper had already ruled out a reverse bound uniform in $n$, but its counterexample for that question uses a support that grows with $n$.



**Theorem 1**. *For every real $m>2$, the supremum of $d_{m-1}d_{m+1}/d_m^2$ over nonconstant lists is $1$ for $n=2$ and $+\infty$ for $n\geq3$. For $m=2$ the natural definition gives $d_1=0$ and the ratio is identically zero.*





*Proof.* For two values, rescale to $t,1$ with $0<t<1$, let $p\in(0,1)$ be the mass at $1$, and set $\mu=p+(1-p)t$. Then $d_k=p+(1-p)t^k-\mu^k$. Expanding the products gives $$d_m^2-d_{m-1}d_{m+1}
 =p(1-p)(1-t)^2
 \left\{\mu^{m-1}\bigl[(1-p)+pt^{m-1}\bigr]-t^{m-1}\right\}.$$ The term in braces is positive: by Jensen’s inequality $(1-p)+pt^{m-1}\geq((1-p)+pt)^{m-1}$, and $\mu((1-p)+pt)=t+p(1-p)(1-t)^2>t$. This proves the upper bound. Letting $t\downarrow0$ and then $p\downarrow0$ gives the limiting ratio $1$, because the first limit is $$\frac{(1-p^{m-2})(1-p^m)}{(1-p^{m-1})^2}.$$

For three values, take $s,2s,1$ with masses $(1-s^m)/2,(1-s^m)/2,s^m$, respectively, and send $s\downarrow0$. Put $A_k=(1+2^k)/2$. The mean is asymptotic to $3s/2$, and the $k$-th moment is $(1-s^m)A_k s^k+s^m$. Therefore $$\begin{aligned}
 d_{m-1}&\sim\bigl[A_{m-1}-(3/2)^{m-1}\bigr]s^{m-1},\\
 d_m&\sim\bigl[1+A_m-(3/2)^m\bigr]s^m,\qquad
 d_{m+1}\sim s^m .
\end{aligned}$$ The bracketed coefficients are positive by strict convexity. The ratio diverges like a positive constant times $1/s$. For $n>3$, split one mass into positive masses at the same value. One may perturb those values to distinct positive points for each fixed $s$ by continuity. The assertion at $m=2$ follows directly from $d_1=0$. ◻



# Relation to the proposed lower bound

After Question 2, Simić reports $C_{m,n}\geq(1+C/m^2)^{n-1}$ from a binomial example. That claimed bound does not hold as stated for $n=2$ and $C>0$. Indeed, at $n=2$ the example is an equal-mass two-point law, for which the ratio is strictly below $1$ when the values differ. The obstacle can also be seen from the formulas: writing $a_k=((1-t)^k+(1+t)^k)/2>1$, the example has $d_k^*=a_k^{n-1}-1$. The leading exponential term in its quotient as $n\to\infty$ has base $a_{m-1}a_{m+1}/a_m^2$, but dropping the subtractions is an asymptotic step, not a finite-$n$ bound. This does not affect Simić’s sharp lower inequality or his proof that the reverse bound cannot be uniform in $n$.

# Related Work

Earlier estimates on differences of power means address lower log-convexity bounds and converses with range-dependent constants (Simić 2007; Anwar and Pečarić 2009). Those estimates do not decide whether fixing the number of positive values alone gives a reverse bound.

# AI Usage

OpenAI Dot developed the two-point factorization and the three-point family with a rare large value, and wrote the proof.

# AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the sharp two-point bound, and the three-point asymptotics.





Anwar, Matloob, and Josip Pečarić. 2009. “On Logarithmic Convexity for Differences of Power Means and Related Results.” *Mathematical Inequalities & Applications* 12 (1): 81–90. <https://doi.org/10.7153/mia-12-07>.





Simić, Slavko. 2007. “On Logarithmic Convexity for Differences of Power Means.” *Journal of Inequalities and Applications*, 37359. <https://doi.org/10.1155/2007/37359>.





———. 2009. “A Note on Differences of Power Means.” *Publications de l’Institut Mathématique (N.S.)* 86(100): 35–39. <https://doi.org/10.2298/PIM0900035S>.




