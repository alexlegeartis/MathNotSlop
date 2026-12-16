# An irrational canonical height on projective space (2018)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).


## Original question

Let $B$ be an algebraic curve over an algebraically closed field $k$ of characteristic zero, let $f:\mathbb P^N\to\mathbb P^N$ be a morphism of degree at least two over $k(B)$, and let $P\in\mathbb P^N(k(B))$. Rationality was known for elliptic-curve families and for certain polynomial families. [Benedetto et al., Question 16.7, p. 655](https://www.ams.org/journals/bull/2019-56-04/S0273-0979-2019-01665-6/S0273-0979-2019-01665-6.pdf#page=45) ask:

> Is the canonical height $\hat h_f(P)$ always in $\mathbb Q$?

The question first appeared on 13 June 2018 as [Question 16.14, p. 42](https://arxiv.org/pdf/1806.04980v1#page=42). The example below has $B=\mathbb P^1$ and $N=2$. The dimension-one question of DeMarco and Ghioca is separate.

**Theorem.** There are a degree-four morphism $f:\mathbb P^2\to\mathbb P^2$ over $\mathbb Q(t)$ and a point $P\in\mathbb P^2(\mathbb Q(t))$ such that, with the geometric height over $\mathbb C(t)$,

$$
\hat h_f(P)=\frac23-\sum_{j\geq 0}4^{-(2j^2+j+1)}\notin\mathbb Q.
$$

## Proof

Write $[W:X:Y]$ for homogeneous coordinates. Put $H=WX^2$ and $J=tW^3$. Define $f$ by the homogeneous triple

$$
\mathcal F(W,X,Y)=
\bigl(W(H+J),\ Y(H+J)+t^2X^4,\ (X-W)H+(2Y+2W)J+t^2Y^4\bigr),
$$

and take $P=[1:0:1]$. The entries are homogeneous of degree four and have no common projective zero. If $W=0$, the last two entries are $t^2X^4$ and $t^2Y^4$. If $W\ne 0$ and the first entry vanishes, then $X^2=-tW^2$, hence $X\ne0$, and the second entry is $t^2X^4\ne0$. This argument works over the algebraic closure of $\mathbb Q(t)$ and after substituting any $t=a\in\mathbb C^\times$.

### The orbit modulo $t$

In the chart $W=1$, write $x=X/W$ and $y=Y/W$. Then $f$ sends $(x,y)$ to

$$
\left(y+\frac{t^2x^4}{x^2+t},\quad
      \frac{(x-1)x^2+(2y+2)t+t^2y^4}{x^2+t}\right).
$$

Suppose $x,y\in \mathbb C[[t]]$. The denominator has $t$-adic order zero if $x\bmod t\ne 0$. If $x\bmod t=0$, it is congruent to $t$ modulo $t^2$; after division by $t$ both resulting coordinates remain integral. Hence the orbit of $P$ stays in the affine chart, and its residues follow the map $g:\mathbb A^2(\mathbb C)\to\mathbb A^2(\mathbb C)$, starting at $(0,1)$, where

$$
g(x,y)=
\begin{cases}
 (y,x-1) & \text{if }x\ne 0,\\
 (y,2y+2) & \text{if }x=0 .
\end{cases}
$$

From $(0,m)$ with $m$ a positive integer, the first step gives $(m,2m+2)$. After $2k$ and $2k+1$ further steps the points are, respectively, $(m-k,2m+2-k)$ and $(2m+2-k,m-k-1)$ for $0\le k<m$. Their first coordinates are nonzero, so each step uses the first branch. After $2m$ further steps the next point on $x=0$ is $(0,m+2)$. Starting at $m=1$, the gaps between visits are $4j+3$ for $j\geq0$. Thus the visits occur exactly at the times

$$
n_j=2j^2+j,\qquad j\geq0.
$$

### The degrees of the iterates

Choose a primitive polynomial triple $U_n=(W_n,X_n,Y_n)$ over $\mathbb C[t]$ representing $f^n(P)$. Its height $h_n$ is the largest of the three degrees. Homogenizing to that largest degree gives the associated morphism $\mathbb P^1\to\mathbb P^2$ by sections without a common zero, so the pullback of $\mathcal O_{\mathbb P^2}(1)$ has degree $h_n$. Let $\delta_n$ be $1$ when $n=n_j$ for some $j$, and $0$ otherwise.

There is no finite common polynomial factor of $\mathcal F(U_n)$ away from $t=0$, since the specialization at every $a\ne0$ has no common projective zero. At $t=0$ the polynomial $W_n$ is a unit: otherwise affine integrality would force all entries of $U_n$ to be divisible by $t$. Divide $\mathcal F(U_n)$ by the unit $W_n^4$ in $\mathbb C[[t]]$. Its first entry is $x_n^2+t$, where $(x_n,y_n)=(X_n/W_n,Y_n/W_n)$, and the other entries are multiples of this denominator in $\mathbb C[[t]]$ by affine integrality. The minimum order of the three entries is therefore exactly $\delta_n$. We can choose $U_{n+1}=t^{-\delta_n}\mathcal F(U_n)$.

At infinity use $t^{-1}$ as uniformizer and put $V_n=t^{-h_n}U_n$, which is integral there with nonzero reduction. The coefficients of $t^{-2}\mathcal F$ are integral at infinity and its reduction is the triple $(0,X^4,Y^4)$. Initially the reduction of $V_0=(1,0,1)$ has $Y\ne0$. Whenever the reduction of $V_n$ has $(X,Y)\ne(0,0)$, the triple

$$
t^{-2}\mathcal F(V_n)=t^{-4h_n-2}\mathcal F(U_n)
$$

has nonzero reduction with the same property. Thus the largest degree in $\mathcal F(U_n)$ is $4h_n+2$, and after division by $t^{\delta_n}$ its normalized triple is exactly $t^{-2}\mathcal F(V_n)$. Induction gives

$$
h_0=0,\qquad h_{n+1}=4h_n+2-\delta_n .
$$

The canonical height is $\hat h_f(P)=\lim_{n\to\infty}4^{-n}h_n$. Dividing the recurrence by $4^{n+1}$ and summing yields the claimed formula. The sum has base-four digit $1$ precisely at positions $2j^2+j+1$ after the radix point, and $0$ elsewhere. There are infinitely many ones and the gaps between them tend to infinity. The expansion is not eventually periodic, so the sum is irrational.

## Related Work

[DeMarco and Ghioca, Theorem 1.2](https://arxiv.org/pdf/1602.05614v2#page=3) found irrational *local* canonical heights for maps of $\mathbb P^1$ at points of a completed algebraic closure. Their [Lemma 3.1 and Proposition 3.2](https://arxiv.org/pdf/1602.05614v2#page=8) relate the local height to the base-$d$ expansion of the sequence of orders along the iterates. Their [Question 1.6](https://arxiv.org/pdf/1602.05614v2#page=4) asks about the *global* height of points algebraic over the function field on $\mathbb P^1$. [DeMarco and Mavraki, Theorem 1.2](https://arxiv.org/abs/2107.05982) obtained rationality for points of $\mathbb P^1$ in the Fatou set at every place, via a divisor with rational coefficients. Here $P$ is defined over the function field itself, and the degrees of its iterates determine the global height directly, accounting for all places.

[Mavraki and Schmidt, Theorem 4.1](https://arxiv.org/pdf/2201.10455v4#page=18), published in 2025, characterize height zero for positive-dimensional subvarieties under certain split maps over one-dimensional function fields. That theorem concerns vanishing of a subvariety height rather than rationality of nonzero point heights.

The residue map $g$ also gives a separate negative answer to [Xie’s Question 9.9](https://arxiv.org/pdf/2307.05885v1#page=27) on dynamical Mordell–Lang for piecewise algebraic self-maps over $\mathbb C$ ([published in 2026](https://doi.org/10.1007/978-3-032-04048-0_3)). Its two branches are morphisms on their locally closed domains, as in Xie’s definition. His Example 9.8 illustrates the class with a different two-branch recurrence. For $g$ the return set to $x=0$ is $\{2j^2+j:j\geq0\}$. The set is infinite but has gaps tending to infinity, so it contains no infinite arithmetic progression. This example is piecewise algebraic; it does not give a failure of dynamical Mordell–Lang for a morphism over $\mathbb C$.

## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the example and drafted the proof.

## AI Reviewers

A separate OpenAI Dot pass checked the morphism, the residue orbit, and the degree computation.
