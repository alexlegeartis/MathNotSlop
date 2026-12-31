# A non-infinitely-divisible extG law in dimension two (2002)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

There exists a centered two-dimensional random vector with all moments, every real linear projection of which is a Gaussian variance mixture with an infinitely divisible mixing law, although the joint distribution is not infinitely divisible. This answers a question of Barndorff-Nielsen and Pérez-Abreu (2002) in the smallest possible dimension.

## Original question
A real type-G law is the law of $\sqrt V Z$, where $Z$ is standard normal and $V$ is an independent nonnegative infinitely divisible random variable. A random vector is extG if every deterministic real linear projection is type G. Barndorff-Nielsen and Pérez-Abreu [Barndorff-Nielsen and Pérez-Abreu (2002), Definition 5.1 and p. 313](https://www.mathnet.ru/links/86c8fc60f8d02a89b64d4f5701314f73/tvp3649.pdf#page=13) asked:

> It is an open problem whether the extG property of a random vector $x$ implies that $x$ is infinitely divisible.

The same question appears on p. 315. The authors' Proposition 6.1 supplies a way to construct extG laws by conditioning on a random nonnegative-definite covariance matrix whose rank-one quadratic forms are infinitely divisible.

**Theorem 1.** There is a centered extG vector $X=(X_1,X_2)$ with finite moments of all orders, strictly positive conditionally Gaussian variances, and

$$
\operatorname{Cov}(X_1,X_2)=0,\qquad
\operatorname{Cov}(X_1^2,X_2^2)=-1/400.
$$

Its joint distribution is not infinitely divisible. Such examples exist in every dimension $d\ge2$, and none in dimension one.

## A signed measure with positive projections
Write $\mathbb R_+=[0,\infty)$. Define a finite signed Borel measure $\mu$ on $\mathbb R_+^2$ by

$$
\begin{aligned}
\mu(B)={}&\int_0^2 \mathbf 1_B(u,0)\,du+
\int_0^2 \mathbf 1_B(0,v)\,dv\\
&-\int_0^1\int_0^1 \mathbf 1_B(u,v)\,du\,dv.
\end{aligned}
$$

The two line measures and the square measure are mutually singular, so $\mu$ has mass $3$, total variation $5$, and $\int uv\,\mu(du,dv)=-1/4$.

For $\alpha,\beta\ge0$, let $\mu_{\alpha,\beta}$ be its pushforward under $(u,v)\mapsto\alpha u+\beta v$. This is a nonnegative measure. If $\alpha\ge\beta$ and $\alpha>0$, the first line has pushforward density $\alpha^{-1}\mathbf 1_{[0,2\alpha]}(r)$. The square measure has pushforward density

$$
\frac1\alpha\int_0^1\mathbf 1_{[0,1]}((r-\beta v)/\alpha)\,dv,
$$

which is at most $1/\alpha$ and supported in $[0,\alpha+\beta]\subset[0,2\alpha]$. The first line alone thus dominates the subtracted square, and the second line is nonnegative. This also covers $\beta=0$. Exchange the coordinates if $\beta>\alpha$; at $\alpha=\beta=0$ the pushforward is $3\delta_0$.

## A positive covariance law
Let $f_0(s,t)=e^{-s-t}\mathbf 1_{\{s>0,t>0\}}$, the density of two independent rate-one exponentials, extended by zero to $\mathbb R^2$. For $u,v\ge0$,

$$
f_0(s-u,t-v)\le e^{u+v}f_0(s,t).
$$

Set $M=\int e^{u+v}|\mu|(du,dv)=2(e^2-1)+(e-1)^2<20$ and $\varepsilon=1/100$. Define

$$
f(s,t)=e^{-3\varepsilon}\sum_{n\ge0}\frac{\varepsilon^n}{n!}
(f_0*\mu^{*n})(s,t),\qquad \mu^{*0}=\delta_0.
$$

The shift inequality and the multiplicativity of the exponential under convolution give $|(f_0*\mu^{*n})(s,t)|\le M^n f_0(s,t)$. The series is absolutely convergent and dominated by an integrable multiple of $f_0$. Keeping the zeroth term and bounding the rest gives

$$
e^{-3\varepsilon}(2-e^{\varepsilon M})f_0\le f
\le e^{-3\varepsilon+\varepsilon M}f_0.
$$

The first coefficient is positive since $\varepsilon M<1/5$ and $e^{1/5}<2$. Termwise integration gives $\int f=e^{-3\varepsilon}\sum_n(3\varepsilon)^n/n!=1$. Thus $f$ is a genuine probability density, strictly positive on the open quadrant and with an exponential upper bound.

Let $(S,T)$ have density $f$. Convolution and termwise integration give, for $a,b\ge0$,

$$
\mathbb E e^{-aS-bT}=\frac{1}{(1+a)(1+b)}
\exp\left\{\varepsilon\int(e^{-au-bv}-1)\,\mu(du,dv)\right\}.\tag{1}
$$

At $a=r\alpha,b=r\beta$, with $r,\alpha,\beta\ge0$, this is the Laplace transform of $\alpha S+\beta T$. The first factor is that of a sum of independent scaled exponentials and the second is that of a compound Poisson law with nonnegative finite jump measure $\varepsilon\mu_{\alpha,\beta}$. Zero coefficients and an atom at zero cause no difficulty. Hence every such nonnegative linear projection is infinitely divisible, and strictly positive almost surely for a nonzero coefficient pair.

The identical calculation for the moment generating function is valid when $|a|,|b|<1/2$, by the exponential density bound and compact support of $\mu$. Thus

$$
\log\mathbb E e^{aS+bT}=-\log(1-a)-\log(1-b)
+\varepsilon\int(e^{au+bv}-1)\,\mu(du,dv).
$$

Differentiating once in each variable at zero gives $\operatorname{Cov}(S,T)=\varepsilon\int uv\,\mu(du,dv)=-1/400$.

## Gaussian projections and joint non-divisibility
Let $Z_1,Z_2$ be independent standard normals independent of $(S,T)$, and set $X_1=\sqrt S Z_1$, $X_2=\sqrt T Z_2$. Given $(S,T)$, each real projection $c_1X_1+c_2X_2$ is centered normal with variance $c_1^2 S+c_2^2T$, which is nonnegative infinitely divisible by (1), strictly positive for $c\ne0$. All projections are therefore type G. All moments exist, and conditional centering and independence give $\mathbb E X_1X_2=0$, $\mathbb E X_1^2X_2^2=\mathbb E ST$, $\mathbb E X_1^2=\mathbb E S$, and $\mathbb E X_2^2=\mathbb E T$. The squared covariance is negative as claimed.

**Lemma 1**. *If a centered uncorrelated infinitely divisible pair $(A,B)$ has finite fourth moments, then $\operatorname{Cov}(A^2,B^2)\ge0$.*

*Proof.* For any integer $n\ge2$, write its law as the sum of $n$ iid pairs $(U_j,V_j)$. Each summand has finite fourth moments: the sum of the others has bounded norm on an event of positive probability independent of the first summand, and on this event the triangle inequality bounds the fourth power of the latter's norm by eight times the sum of the whole sum's fourth power and the fixed bound's fourth power. Integration and independence prove the assertion. Centering and uncorrelatedness give $\mathbb E U_1=\mathbb E V_1=\mathbb E U_1V_1=0$ and

$$
\mathbb E U_1^2=\mathbb EA^2/n,\qquad \mathbb E V_1^2=\mathbb EB^2/n.
$$

Expansion of the squared sums, eliminating singleton indices and the two cross-pairings by these zero moments, gives

$$
\mathbb EA^2B^2=n\mathbb EU_1^2V_1^2+n(n-1)\mathbb EU_1^2\,\mathbb EV_1^2.
$$

Hence $\operatorname{Cov}(A^2,B^2)\ge-\mathbb EA^2\,\mathbb EB^2/n$. Let $n\to\infty$. ◻

The lemma rules out infinite divisibility of $X$. Every one-dimensional type-G law is infinitely divisible: its characteristic function is $L_V(t^2/2)$ and its $n$th root is the corresponding normal mixture using an infinitely divisible variance root. This root is nonnegative, since positive probability of lying below any negative threshold would give a negative sum when all $n$ independent copies lie there. For $d>2$, append independent standard normals to $X$; the variance of each projection merely gains a nonnegative constant, while joint infinite divisibility would imply that of the first two coordinates. This proves the theorem.

## Related Work
The original authors' 2000 research report [Barndorff-Nielsen and Pérez-Abreu (2000)](https://www.maphysto.dk/publications/MPS-RR/2000/27.pdf) introduced the same class and covariance criterion without explicitly posing the implication. Their 2002 article [Barndorff-Nielsen and Pérez-Abreu (2002)](https://www.mathnet.ru/links/86c8fc60f8d02a89b64d4f5701314f73/tvp3649.pdf#page=13) recalls Ibragimov's counterexample (Ibragimov (1972)) to joint infinite divisibility from all real projections being infinitely divisible. The additional type-G condition is essential here. Signed measures with positive projections and convolution exponentials are classical, as in Linnik--Ostrovskii (Linnik and Ostrovskii (1977), p. 224) and Giné--Hahn [Giné and Hahn (1983)](https://doi.org/10.1007/BF01844604). In particular Maejima and Rosiński [Maejima and Rosiński (2002), Theorem 4.1](https://doi.org/10.1023/A:1015044726122) use such a signed measure and Gaussianization to construct a *jointly infinitely divisible* vector that is not of their multivariate type-G class, despite its lower-dimensional projections belonging to the corresponding type-G classes. This differs from failure of infinite divisibility in the specified extG class. The contributions here are the positive-quadrant construction, its negative covariance, and the resulting two-dimensional extG example. The Gaussian-conditioning criterion itself is already Proposition 6.1 of [Barndorff-Nielsen and Pérez-Abreu (2002)](https://www.mathnet.ru/links/86c8fc60f8d02a89b64d4f5701314f73/tvp3649.pdf#page=13).

Horn and Steutel [Horn and Steutel (1978)](https://doi.org/10.1016/0304-4149(78)90056-X) discuss necessary conditions for nonnegative multivariate infinitely divisible laws; their abstract identifies conditions on linear combinations but does not establish a type-G counterexample. Wesołowski [Wesołowski (1993)](https://doi.org/10.1007/BFb0084495) assumes joint infinite divisibility in studying Gaussian conditional structures. Later work on distributions concentrated on cones [Pérez-Abreu and Rosiński (2007)](https://doi.org/10.1007/s10959-007-0076-z) treats already infinitely divisible laws. Lindner's 2024 discussion [Lindner (2024)](https://doukhan.perso.cyu.fr/pdf/conf5/slides2024/Lindner.pdf#page=61) revisits the general failure of marginal infinite divisibility to imply joint infinite divisibility, without the type-G requirement. The full Horn--Steutel article was not available for comparison. No claim is made to originate the generic projected-measure or Gaussian-conditioning methods.

## AI Usage

OpenAI Dot developed the positive-quadrant construction and fourth-moment argument and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher verified the original question, the full probability construction and moment obstruction, and examined the relevant prior work.

## References

- [Barndorff-Nielsen and Pérez-Abreu (2002)](https://www.mathnet.ru/links/86c8fc60f8d02a89b64d4f5701314f73/tvp3649.pdf#page=13)
- [Barndorff-Nielsen and Pérez-Abreu (2000)](https://www.maphysto.dk/publications/MPS-RR/2000/27.pdf)
- [Giné and Hahn (1983)](https://doi.org/10.1007/BF01844604)
- [Horn and Steutel (1978)](https://doi.org/10.1016/0304-4149(78)90056-X)
- [Lindner (2024)](https://doukhan.perso.cyu.fr/pdf/conf5/slides2024/Lindner.pdf#page=61)
- [Maejima and Rosiński (2002)](https://doi.org/10.1023/A:1015044726122)
- [Pérez-Abreu and Rosiński (2007)](https://doi.org/10.1007/s10959-007-0076-z)
- [Wesołowski (1993)](https://doi.org/10.1007/BFb0084495)
- Ibragimov (1972)
- Linnik and Ostrovskii (1977), p. 224
- I. A. Ibragimov. On a problem of C. R. Rao on i.d. laws. Sankhyā, Series A, 34:447–448, 1972.
- Yu. V. Linnik and I. V. Ostrovskii. Decomposition of Random Variables and Vectors. AMS, 1977.
