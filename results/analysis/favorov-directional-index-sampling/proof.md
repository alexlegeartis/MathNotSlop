# Question

Bandura and Skaskiv (A. I. Bandura and Skaskiv 2008, 177–78) ask for the minimum requirements on a set of base points such that the largest index among the associated parallel slices recovers the global index. They attribute the earlier posing to their 2007 paper; their monograph (A. Bandura and Skaskiv 2016, sec. 1.5) credits the question to S. Yu. Favorov. It is Problem 12 of (A. I. Bandura and Skaskiv 2015, 107). Write a supremum to include the infinite case.

Fix a nonzero direction $b$ in $\mathbb C^n$. A set $A$ works for every entire function and every positive continuous weight if and only if $A+\mathbb C b$ is dense. In particular, testing only finite-index polynomials with $L\equiv1$ already forces this condition. We do not assert necessity for each prescribed weight separately.

# Proof

Write $D_b^mF$ for the $m$th derivative along $b$. The inequality defining index at most $N$ compares $|D_b^mF|/(m!L^m)$ with the maximum over orders $0,\ldots,N$. A uniform bound on the sampled slices gives these inequalities on $A+\mathbb C b$, and continuity extends them to its closure. This is the dense-set sufficiency from (A. I. Bandura and Skaskiv 2008; A. Bandura and Skaskiv 2016) applied to the union of the sampled lines.

For necessity let $q=n-1\ge1$. Choose coordinates $(x,t)\in\mathbb C^q\times\mathbb C$ with $D_b=\partial_t$. If the projected sample misses a ball around $x_0$, there is a uniform lower bound $\delta>0$ on the distance from sampled $x$ to $x_0$. For any integer $M>q$ use the polynomial $$F(x,t)=t^M+C\sum_{i=1}^{q}(x_i-x_{0,i})t^{i-1},\qquad L=1.$$ Its global index is exactly $M$, by the order-$M$ zero at $(x_0,0)$ and the degree bound.

When $|t|\le M^2$, translation of a polynomial of degree less than $q$ gives a triangular linear isomorphism from its coefficient vector to its Taylor coefficients at $t$, with inverse uniformly bounded on that disk. At each sampled $x$, one of the first $q$ Taylor coefficients of the low-degree polynomial therefore has modulus at least a positive constant times $C\delta$. All Taylor coefficients of $t^M$ are uniformly bounded there. Taking $C$ sufficiently large makes one coefficient of $F$ of order less than $q$ dominate every coefficient of order at least $q$.

When $|t|\ge M^2$, the $q$th derivative is a nonzero constant times $t^{M-q}$. Its maximum modulus on the circle of radius $2$ about $t$ is at most $e^{1/2}|D_b^qF(x,t)|$, since $2(M-q)/M^2\le 1/2$. For $k\ge1$, Cauchy’s estimate bounds the normalized derivative of order $q+k$ by $$e^{1/2}2^{-k}\frac{q!k!}{(q+k)!}\frac{|D_b^qF(x,t)|}{q!}
 <\frac{|D_b^qF(x,t)|}{q!}.$$ Thus every sampled slice has index at most $q<M$. This proves necessity. For $n=1$, every nonempty sample includes the sole slice, as the criterion says.

#### Related work.

The sufficiency of dense points and dense transverse sets was established in (A. I. Bandura and Skaskiv 2008; A. Bandura and Skaskiv 2016). The new direction proved here is necessity for a universal sampling set.

# AI Usage

OpenAI Dot developed the polynomial obstruction and the all-dimensional Taylor-coefficient argument, checked the primary sources, and prepared this note.

# AI Reviewers

A separate OpenAI Dot research agent independently checked quotient coordinates, the translation matrix and derivative-tail estimates, the universal quantifiers, and the original and antecedent sources.





Bandura, Andriy I., and Oleh B. Skaskiv. 2008. “Sufficient Sets for Boundedness of L-Index in Direction for Entire Functions.” *Matematychni Studii* 30: 177–82. <https://doi.org/10.30970/ms.30.2.177-182>.





———. 2015. “Open Problems for Entire Functions of Bounded Index in Direction.” *Matematychni Studii* 43: 103–9. <https://doi.org/10.15330/ms.43.1.103-109>.





Bandura, Andriy, and Oleh Skaskiv. 2016. “Entire Functions of Several Variables of Bounded Index.” <https://arxiv.org/abs/1508.07486v2>.




