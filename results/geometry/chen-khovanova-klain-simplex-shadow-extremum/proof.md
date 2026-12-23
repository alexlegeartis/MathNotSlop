# The conjectured value

Say that $L$ covers the shadows of $K$ if every hyperplane projection of $L$ contains a translate of the corresponding projection of $K$. Chen, Khovanova and Klain conjectured in 2011 that the sharp volume ratio $|K|/|L|$ in dimension three is the value of their pair (14), $1.1633587\ldots$ (Chen, Khovanova, and Klain 2014, sec. 7, p. 16 of the preprint; journal p. 1174). Chen subsequently proposed the analogous Minkowski interpolation mechanism in all dimensions (Chen 2012, sec. 4, Conjecture 1). The following result refutes the sharp numerical prediction and the proposed same-simplex family. It does not settle the separate $n/(n-1)$ upper-bound conjecture or give the sharp ratio when the covering host is unrestricted.



**Theorem 1**. *For a fixed $n$-simplex $L$, $n\ge2$, the maximum of $|K|/|L|$ over all convex bodies $K$ whose shadows $L$ covers is $$\frac{n}{(n-1)(2-r)^{n-1}},
 \qquad r=\left(\frac{n}{n+1}\right)^{1/(n-1)} .$$ The maximizing $K$ is unique up to translation. In dimension two the formula gives the already known $3/2$.*



# Barycentric description

An orthogonal projection followed by a linear isomorphism describes every surjective linear map to dimension $n-1$. Thus the all-shadow condition, like the volume ratio, is affine invariant. Take $L=\Delta=\{x_i\ge0,\ \sum_i x_i=1\}$ in the affine plane $H_1$ in $\mathbb R^{n+1}$; its direction space is $H_0=\{\sum_i x_i=0\}$. Write $m_i=\min_K x_i$ and let $g_i$ be the gradient in $H_0$ of the barycentric coordinate $x_i$.

We claim that shadow covering is equivalent to $$\min_K(x_i+x_j)+\sum_{k\ne i,j}m_k\ge0
 \qquad (i<j).                                      \tag{1}$$ For necessity, choose a hyperplane direction containing the $n$ vectors $g_i+g_j$ and $g_k$ for $k\ne i,j$, which sum to zero. A shadow translation in this direction makes each affine coordinate sum $x_i+x_j$, and each remaining $x_k$, nonnegative after adding its gradient paired with the translation. Take the individual minima and add; the translation terms cancel.

Conversely, any at most $n$ points translate into $\Delta$ if their coordinate minima sum to a nonnegative number. The lower bounds for the coordinates of the translation then sum to a nonpositive number, and one can choose those coordinates with sum zero. Assign each of the $n+1$ coordinate minima to a point attaining it. Some point supplies two; the sum of all the minima is at least the left side of the corresponding (1). For a fixed projection onto $E$, the compact sets $\Delta_E-x_E$ for $x\in K$ therefore have intersecting $n$-element subfamilies. Helly’s theorem in the $(n-1)$-plane $E$, followed by compactness, gives a common translation. This is the barycentric form of the shadow/inscribed-simplex correspondence of Klain (Klain 2010).

Set $a=-\sum_i m_i$ and $p_i=x_i-m_i$. Then $a\ge0$, and (1) says that the translated $K$ lies in $$P_a=\left\{p_i\ge0,\quad\sum_i p_i=1+a,\quad
                       p_i+p_j\ge a\ \ (i<j)\right\}.$$ Each coordinate minimum of the translated $K$ is zero. At a point with $p_i=0$ the remaining $n$ coordinates are at least $a$; hence $a\le1/(n-1)$. Conversely, for each such $a$, $P_a$ is full-dimensional in its plane and all its coordinate minima are zero: set one coordinate to zero and the rest to $(1+a)/n$. Translating the whole plane to $H_1$ and applying (1) shows that $P_a$ is feasible. A proper closed convex subset of $P_a$ has strictly smaller volume.

# Volume and optimization

Let $S=1+a$. In the chamber $p_1\le\cdots\le p_{n+1}$ put $z_0=p_1,\ z_j=p_{j+1}-p_j$ and $x_j=(n+1-j)z_j$ for $0\le j\le n$. The unrestricted ordered simplex becomes $x_j\ge0,\ \sum_j x_j=S$, with constant Jacobian. The pair constraints amount to $p_1+p_2\ge a$. Thus the discarded region in the first two coordinates is the triangle $x_0/b+x_1/c<1$, with $b=(n+1)a/2$ and $c=na$. It lies in $x_0+x_1\le S$ throughout the admissible range.

By symmetry the volume ratio is the ratio in one ordered chamber. Integrating out the remaining simplex coordinates gives the discarded ratio $$n(n-1)\int_0^b\int_0^{c(1-x/b)}
          (S-x-y)^{n-2}\,dy\,dx
 =S^n-\frac{c(S-b)^n-b(S-c)^n}{c-b}.$$ The equality follows by two integrations of affine powers; for $a=0$ use the limiting expression. Subtracting from $S^n$, and writing $z=(n-1)a$, gives $$F_n(z)=\frac{2n(1-z/2)^n-(n+1)(1-z)^n}{n-1},
 \qquad 0\le z\le1.$$ The derivative has the sign of $(n+1)((1-z)/(1-z/2))^{n-1}-n$, which strictly decreases from positive to negative. The sole maximum is at $z=2(1-r)/(2-r)$, giving the formula in the theorem. The unique optimal $a$ and the strictness for proper convex subsets yield uniqueness up to translation.

# Why the proposed interpolation loses

Normalize the covering simplex to $\Delta$. A Minkowski combination $q\Delta-b\Delta$, $q,b\ge0$, has shifted barycentric coordinates $p_i=qv_i+b(1-w_i)$ with $v,w\in\Delta$. Its sum is $q+nb$, and every smallest pair sum is $b$. By (1) it is feasible precisely if $q+(n-1)b\le1$. A nonzero such body with strict inequality may be enlarged by scaling both coefficients, so only equality can maximize the ratio. At equality it lies inside $P_b$, but every coordinate of the interpolation is at most $1-(n-2)b$. For $n\ge3$ and $b>0$, $P_b$ contains the point $$(b/2,\ldots,b/2,\ 1+b-nb/2),$$ whose last coordinate is strictly larger. Thus it has strictly greater volume. If $b=0$, the ratio is only $1$, below the simplex-host optimum.

In particular pair (14), on normalization, has $q=(1+\sqrt{56})/11$ and $b=(1-q)/2$; the strict inclusion refutes its claimed sharpness without rounding. For instance the new family has ratio $597/512$ at $n=3,\ a=1/8$, and its maximum is at $a=(5-2\sqrt3)/13$. The interpolation conjecture is also indexed as [MathDB 322838](https://mathdb.com/p/322838/the-simplex-inverted-simplex-conjecture-for-volume-ratios). The unrestricted optimum may be larger still.

# AI Usage

OpenAI Dot developed the barycentric pair criterion, the ordered-chamber volume calculation, and the strict comparison with the proposed interpolation family, and wrote the proof. No formal verification or computer search is claimed.

# AI Reviewers

An independent OpenAI reviewer checked the shadow equivalence, the chamber integral and unique maximizer, the exact old-pair comparison, and the original conjecture’s scope.





Chen, Christina. 2012. “Maximizing Volume Ratios for Shadow Covering by Tetrahedra.” <https://arxiv.org/abs/1201.2580>.





Chen, Christina, Tanya Khovanova, and Daniel A. Klain. 2014. “Volume Bounds for Shadow Covering.” *Transactions of the American Mathematical Society* 366 (3): 1161–77. <https://doi.org/10.1090/S0002-9947-2013-05855-2>.





Klain, Daniel A. 2010. “Containment and Inscribed Simplices.” *Indiana University Mathematics Journal* 59: 1231–44. <https://arxiv.org/abs/0905.3514>.




