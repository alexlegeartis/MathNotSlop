# Original question

Problem 25 on Wickstead’s list from the 2014 Leiden workshop (Wickstead 2017) asks, in its concrete final clause, whether the result with $1$ a resolvent pole can be extended to higher pole orders:

> “be proved for orders higher than 2?” *[Wickstead, Problem 25 (2014)](https://doi.org/10.1007/s11117-017-0488-7)*

# Related Work

The referenced survey gives the exact statement in Theorem 4.3.8 and asks the same question at the end of Section 4.3 (Mouton and Raubenheimer 2017). The result concerns a positive $a$ with spectrum $\{1\}$ in an ordered Banach algebra with closed cone. Mouton’s original Corollary 4.9 (Mouton 2003) gives $a\geq 1$ at pole orders one and two, and $(a-1)^{m-1}\geq0$ at order $m$. A targeted search through December 2026 did not identify an earlier higher-pole counterexample.



**Theorem 1**. *For every integer $m\geq3$, there is a finite-dimensional commutative complex Banach algebra with a closed, proper, $1$-normal algebra cone generating a real form, and $a\geq0$ with spectrum $\{1\}$ and exact resolvent pole order $m$, such that $a^s\geq0$ for every $s\geq0$ but $a-c1\not\geq0$ for every $c>0$. Moreover, $(a-1)^j\not\geq0$ for $1\leq j<m-1$.*





*Proof.* Let $A=\mathbb C[t]/(t^m)$ with the coefficient $\ell^1$ norm, which is submultiplicative by truncated convolution. For $s\geq0$, put $$a_s=\exp(st)=\sum_{j=0}^{m-1}\frac{s^j}{j!}t^j,\qquad
C=\overline{\operatorname{cone}}\{a_s:s\geq0\},\qquad a=a_1.$$ Here the conic hull consists of finite linear combinations with nonnegative real coefficients. The identity belongs to $C$ and $a_s a_u=a_{s+u}$, so multiplication preserves $C$. Elements of $C$ have nonnegative real coefficients. This implies properness and $1$-normality: $0\leq x\leq y$ implies $\|x\|\leq\|y\|$. By the Vandermonde determinant, $a_0,\dots,a_{m-1}$ span the real coefficient algebra over $\mathbb R$, so $C-C$ is that real form. The analytic logarithm of $a$ near its spectrum is $t$, and hence $a^s=a_s$.

Put $x=a-1=t u(t)$ with $u(0)=1$. Then $x^m=0$ but $x^{m-1}=t^{m-1}\neq0$. The resolvent for $\lambda\neq1$ is $$(\lambda1-a)^{-1}=\sum_{j=0}^{m-1}\frac{x^j}{(\lambda-1)^{j+1}},$$ so the spectrum and pole order are as claimed. For $z=\sum c_jt^j$ in the real coefficient algebra set $L(z)=c_0-2c_1+2c_2$. Since $L(a_s)=(s-1)^2$, the functional $L$ is nonnegative on $C$. But $L(a-c1)=-c$, so $a-c1$ is not positive for any $c>0$.

For the last assertion, write $d=m-1$. For any finite conic combination, $j!c_j$ is the $j$-th moment of a finite positive measure on $[0,\infty)$. Hölder’s inequality gives $$j!c_j\leq c_0^{1-j/d}(d!c_d)^{j/d}\qquad(0<j<d).$$ The same bound holds on $C$ by continuity. Thus an element of $C$ with zero constant coefficient is a nonnegative multiple of $t^d$, and $t^d$ belongs to $C$ as the limit of $d!s^{-d}a_s$ as $s$ tends to infinity. Each $x^j$ for $1\leq j<d$ has coefficient $1$ at $t^j$ and zero constant coefficient, so it is not in $C$. ◻



#### Scope.

The counterexample answers the higher-pole clause of Problem 25, not its broader request about possible improvements to other theorems. It concerns a cone in an ordered Banach algebra, not the separate theorem for positive operators on Banach lattices stated as Theorem 4.3.7 in (Mouton and Raubenheimer 2017).

# AI Usage

OpenAI Dot constructed the semigroup cone and proved the separating inequality and the obstruction for all lower powers of $a-1$. No computational proof was used.

# AI Reviewers

An independent AI reviewer checked the original higher-pole clause, the cone and spectrum hypotheses, and the separation argument.





Mouton, Sonja. 2003. “A Spectral Problem in Ordered Banach Algebras.” *Bulletin of the Australian Mathematical Society* 67 (1): 131–44. <https://doi.org/10.1017/S0004972700033591>.





Mouton, Sonja, and Heinrich Raubenheimer. 2017. “Spectral Theory in Ordered Banach Algebras.” *Positivity* 21: 755–86. <https://doi.org/10.1007/s11117-016-0440-2>.





Wickstead, A. W. 2017. “Ordered Banach Algebras and Multi-Norms: Some Open Problems.” *Positivity* 21: 817–23. <https://doi.org/10.1007/s11117-017-0488-7>.




