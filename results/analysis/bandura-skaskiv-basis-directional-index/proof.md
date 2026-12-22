# Question

Problem 11 of (A. I. Bandura and Skaskiv 2015) asks whether bounded directional $L$-index on the vectors of a complex basis forces bounded directional $L$-index in every direction. The same weight must satisfy the local comparison condition $Q_b$ in each basis direction. The authors explain that their earlier affirmative proof was incorrect; the question is repeated in (A. Bandura and Skaskiv 2016, 161).

For a nonzero direction $b$, the index is the least $N$ such that at every point $u$ and for each $m\ge0$, the quantity $|D_b^mF(u)|/(m!L(u)^m)$ is at most its maximum over $0\le m\le N$. The condition $L\in Q_b$ means that for every $\eta>0$, the ratios $L(u+tb)/L(u)$ are bounded above and away from zero uniformly for $|t|\le\eta/L(u)$.

# An entire graph with high diagonal contact

Let $a_j=2^j$ and $g(z)=\prod_{j\ge1}(1-z/a_j)^j$. Since $\sum_jj/a_j=2$, the product converges locally uniformly, its zeros have the indicated orders, and $|g(z)|\le e^{2|z|}$. Cauchy’s estimate on the unit circle about $z$ gives $|g'(z)|\le e^{2|z|+2}$. Take the entire primitive $f(0)=0,\ f'=e^g$, and set $$F(z,w)=f(z)-w,\qquad L(z,w)=4e^4e^{2|z|}.$$ In each direction $b=(b_1,b_2)$, the defining displacement for $Q_b$ changes $\log L$ by at most $2|b_1|\eta/(4e^4)$. Thus $L$ is admissible in every direction.

For $|h|\le 2/L(z,w)$ the derivative estimate gives $|g(z+h)-g(z)|\le 1/2$. Cauchy’s estimate applied to $f'$ gives, for $m\ge2$, $$\frac{|f^{(m)}(z)|}{m!L^m}\le
 \frac{e^{1/2}}{m\,2^{m-1}}\frac{|f'(z)|}{L}<\frac{|f'(z)|}{L}.$$ In the second coordinate all derivatives beyond the first vanish. The two coordinate indices are exactly one, since $F=0$ on the graph of $f$ while both first derivatives there are nonzero.

At $(a_j,f(a_j))$ the diagonal restriction is $f(a_j+t)-f(a_j)-t$. Its derivative $e^{g(a_j+t)}-1$ vanishes to order $j$, so the restriction has a zero of order $j+1$. These arbitrarily high orders preclude a finite diagonal index for any positive weight.

#### Related work.

The bounded-index literature also studies joint-coordinate derivatives and variable directions; these are not the fixed-basis implication at issue here. The exact conjecture remains explicitly listed in the 2016 manuscript (A. Bandura and Skaskiv 2016).

# AI Usage

OpenAI Dot developed the entire-graph counterexample and the common-weight Cauchy estimate, checked the primary sources, and prepared this note.

# AI Reviewers

A separate OpenAI Dot research agent independently checked weight admissibility, both coordinate estimates, diagonal contact, and the original formulation.





Bandura, Andriy I., and Oleh B. Skaskiv. 2015. “Open Problems for Entire Functions of Bounded Index in Direction.” *Matematychni Studii* 43: 103–9. <https://doi.org/10.15330/ms.43.1.103-109>.





Bandura, Andriy, and Oleh Skaskiv. 2016. “Entire Functions of Several Variables of Bounded Index.” <https://arxiv.org/abs/1508.07486v2>.




