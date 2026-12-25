# The conjecture

In [Maaß, 2003](https://www.maass.name/Dissertation.pdf#page=66) (Conjecture 3.4.6, Eq. (3.21), p. 56), restated as Conjecture 4.6 in [Maaß, 2004](https://www.maass.name/LevysMetric.pdf#page=12) (p. 12), Maaß asks for the bound 

$$
d_L(S_n,T_n)\le
 \left[\frac{4^{m-1}}m\sum_{i=1}^n
    \bigl(\mathbb E|X_i|^m+\mathbb E|Y_i|^m\bigr)
 \right]^{1/(m+1)},\tag{1}
$$

 where $m\in\mathbb N$, $S_n=\sum_iX_i$, $T_n=\sum_iY_i$, and $\mathbb EX_i^j=\mathbb EY_i^j$ for $1\le j<m$. The stated hypothesis is pairwise independence. We distinguish that literal condition from the stronger mutual independence used in the replacement argument. Write $M=\sum_i(\mathbb E|X_i|^m+\mathbb E|Y_i|^m)$.

**Theorem 1**. Under pairwise independence, (1) holds for $m=1,2$ and fails for every $m\ge3$ (indeed no finite universal coefficient in place of $4^{m-1}/m$ works). Under mutual independence within each row, (1) holds for every $m\in\mathbb N$.
For $m=1$, Markov's inequality and $\mathbb E|S_n-T_n|\le M$ imply $d_L\le M^{1/2}$. For $m=2$, the two rows can first be coupled independently without changing their marginal sum laws. Equal means and pairwise independence within each row give $\mathbb E(S_n-T_n)^2\le M$, so Chebyshev gives $d_L\le M^{1/3}$, stronger than (1).

For $m\ge3$, let $n=2^r-1$, $U$ uniform on $\mathbb F_2^r$, and $X_a=(-1)^{a\cdot U}/\sqrt n$ for each nonzero $a\in\mathbb F_2^r$. Let $Y_a$ be iid fair signs divided by $\sqrt n$, independent of $U$. The full collection is pairwise independent because distinct nonzero binary vectors are linearly independent. Corresponding marginal distributions are identical, so all moments match. Yet the sum $S_n$ is $\sqrt n$ with probability $1/(n+1)$ and $-1/\sqrt n$ otherwise, by the character sum over $\mathbb F_2^r$. Thus $S_n\to0$ in probability, whereas $T_n\Rightarrow N(0,1)$, so the Lévy distance tends to the positive distance between these limiting laws. On the other hand $M=2n^{1-m/2}\to0$. This disproves (1) under the literal hypothesis.

# An optimal cutoff

Let $U_{m-1}$ denote the Chebyshev polynomial of the second kind, and $P(t)=U_{m-1}(2t-1)$, which has leading coefficient $4^{m-1}$. On $[0,1]$ set $q(t)=\operatorname{sgn}P(t)$. For $0\le j\le m-2$, 

$$
\int_0^1t^j q(t)\,dt=0,\qquad
 \int_0^1|P(t)|\,dt=1.
$$

 To see this, substitute $t=(1+\cos\theta)/2$; $U_{m-1}(\cos\theta)=\sin(m\theta)/\sin\theta$. The factor $(1+\cos\theta)^j\sin\theta$ is a linear combination of $\sin(l\theta)$ for $1\le l\le j+1<m$. These are orthogonal on $[0,\pi]$ to $\operatorname{sgn}(\sin m\theta)$: extend both as odd $2\pi$-periodic functions and use invariance of the latter under shifts by $2\pi/m$. The second identity follows by integrating $|\sin(m\theta)|/2$. Consequently 

$$
\int_0^1(1-t)^{m-1}q(t)\,dt=(-1)^{m-1}/4^{m-1}.
$$

 Put $K=4^{m-1}(m-1)!$ and 

$$
f(x)=1+(-1)^m K\int_0^x\frac{(x-t)^{m-1}}{(m-1)!}\,q(t)\,dt,
 \qquad 0\le x\le1 .
$$

 Extend by one to the left and zero to the right. The moment identities give $f(1)=0$ and all derivatives of orders $1,\ldots,m-1$ vanish at both endpoints. Hence $f\in W^{m,\infty}(\mathbb R)$ with $\|f^{(m)}\|_\infty=K$.

For $m=1$ the cutoff is linear on the interval. For $m\ge2$, $f'<0$ near zero since $f^{(m)}=-K$ there. If $f'$ had a zero in $(0,1)$, successive Rolle arguments, using vanishing endpoint derivatives through order $m-1$, would force at least $m+1$ distinct zeros of $f^{(m-1)}$. But this is a continuous piecewise-linear function with nonzero slopes on the $m$ intervals between the roots of $P$ and the endpoints, and it has at most $m$ distinct zeros. Thus $f'<0$ on $(0,1)$, so $0\le f\le1$.

The derivative norm is optimal among $W^{m,\infty}$ transitions with the same constant extensions. For any such $g$, integration by parts or the terminal Taylor identities yield orthogonality of $g^{(m)}$ to polynomials of degree at most $m-2$ and $\int_0^1(1-t)^{m-1}g^{(m)}(t)\,dt=-(m-1)!$. Testing against $P$ gives $K=|\int Pg^{(m)}|\le\|g^{(m)}\|_\infty\int|P|=\|g^{(m)}\|_\infty$. This is a perfect-spline construction, a classical technique de Boor (1978); optimality here concerns the cutoff norm, not the best probability-inequality constant.

# Independent replacement

Now suppose the summands in each row are mutually independent. Couple the rows independently. For any $x\in\mathbb R$, $h>0$, set $g(z)=f((z-x)/h)$. Then $\mathbf1_{\{z\le x\}}\le g(z)\le\mathbf1_{\{z\le x+h\}}$. The $(m-1)$st order Taylor formula with bounded weak $m$th derivative gives remainder at most $K|z|^m/(m!h^m)$. Replace summands in $S_n$ one by one by their matched $Y_i$. Conditional on the remaining hybrid sum, all lower Taylor terms agree by moment matching and independence. Summation gives 

$$
F_{S_n}(x)\le \mathbb E g(S_n)
 \le \mathbb E g(T_n)+\frac{4^{m-1}}{m h^m}M
 \le F_{T_n}(x+h)+\frac{4^{m-1}}{m h^m}M.
$$

 Interchange the sums for the reverse inequality. Choosing $h=(4^{m-1}M/m)^{1/(m+1)}$ yields (1) by the definition of the Lévy metric; $M=0$ follows by a limit (both rows are zero almost surely). This completes the all-orders independent version, including every order left open by the original paper.

# AI Usage

OpenAI Dot developed the finite-field counterexample and the all-order cutoff argument, and checked the primary conjectures and classical spline antecedents.

# AI Reviewers

An independent OpenAI Dot review checked the exact primary hypotheses, pairwise example, orthogonality, spline endpoint conditions, zero count and independent replacement. No external peer review or formal kernel verification is claimed.
