# An irrational deepest centerpoint of a rational trapezoid (2015)

Written by Alexey Kravatskiy. Research led by OpenAI Dot.

## Original question

For a convex body $P\subset\mathbb R^2$, denote its normalized halfspace depth at $q$ by
$$
 D_P(q)=\inf_{u\in S^1}\frac{|P\cap\{x:\langle u,x-q\rangle\ge0\}|}{|P|}.
$$
A centerpoint in the sense of Basu and Oertel [Definition (1)](https://arxiv.org/pdf/1511.08609v1#page=1) is a maximizer of $D_P$.
For uniform measure on a convex body this is the Winternitz point of symmetry, also called the Tukey median. In Remark 9 of their 2015 preprint [p. 8](https://arxiv.org/pdf/1511.08609v1#page=8), the authors ask:
> Is the centerpoint of a rational polytope rational?

They also ask, conditionally, whether its encoding size is polynomially bounded in the size of an irredundant rational description. The 2017 journal version retains the rationality question [Section 4.1.1, p. 883](https://doi.org/10.1137/16M1092908). The distinction from any point of depth at least $1/(d+1)$ in dimension $d$ is important: the question concerns the exact maximizer.

## Theorem

The rational trapezoid
$$
 P=\{(X,Y)\in\mathbb R^2:\ \tfrac13\le Y\le1,\quad |X|\le Y\}
$$
has unique centerpoint
$$
 q_*=\left(0,\frac{3+2\sqrt3}{9}\right),
$$
of depth $(1+\sqrt3)/6$.
In particular, a rational polytope need not have a rational centerpoint.

## Proof

Put $a=1/3$, $V=|P|=1-a^2=8/9$, and
$$
 z=\frac{1+\sqrt{1+3a^2}}3=\frac{3+2\sqrt3}{9}.
$$
Then $2/3<z<3/4$, and the quadratic equation for $z$ gives
$$
 d=z^2-a^2=2z(1-z).
$$
Since $t\mapsto 2t(1-t)$ is strictly decreasing for $t>1/2$,
$0<d<4/9=V/2$.

### All halfplanes through $q_*=(0,z)$.

We work with unnormalized area; dividing by $V$ gives depth.
Reflection across $X=0$ reduces all nonvertical lines through $q_*$ to the form $Y=z+mX$ for $m\ge0$. The vertical line cuts $P$ into equal halves. For finite slope $m$, let $L(m)$ and $U(m)=V-L(m)$ denote the areas below and above the line. Set
$$
 m_b=1-z,\qquad m_a=3z-1,\qquad
 m_*=\frac{1-z}{2z-1}.
$$
We have $0<m_b<m_*<m_a$, because $0<2z-1<1$ and
$$
 (3z-1)(2z-1)-(1-z)=2z(3z-2)>0.
$$

First suppose $0\le m\le m_b$. The line meets both sloping sides at heights $z/(1+m)$ and $z/(1-m)$ in $[a,1]$. The lower part is the wedge triangle with vertices
$$
 (0,0),\quad(-z/(1+m),z/(1+m)),\quad
 (z/(1-m),z/(1-m)),
$$
minus the apex triangle of height $a$. Hence
$$
 L(m)=\frac{z^2}{1-m^2}-a^2\ge d.
$$
It is nondecreasing there, so $U(m)\ge U(m_b)$, and $L(0)=d$.

Next let $m_b\le m\le m_a$. The upper part is a triangle with horizontal base from $(-1,1)$ to $((1-z)/m,1)$ and third vertex on the left sloping side at height $z/(1+m)$. Thus
$$
 U(m)=\frac12\left(1+\frac{1-z}{m}\right)
                \left(1-\frac{z}{1+m}\right)
      =\frac{(m+1-z)^2}{2m(1+m)}.
$$
Writing $s=1-z$, differentiation shows that the sign of $U'(m)$ equals the sign of
$$
 2m(1+m)-(m+s)(1+2m)=(2z-1)m-(1-z).
$$
The minimum is at $m_*$, where substitution gives
$U(m_*)=2z(1-z)=d$.
Moreover $U(m)\le\max(U(m_b),U(m_a))$, or equivalently
$$
 L(m)\ge\min(L(m_b),L(m_a)).
$$
We already know $L(m_b)\ge d$; the other endpoint follows from the final case.

If $m\ge m_a$, the line cuts both horizontal sides, and for every $Y\in[a,1]$ the threshold $(Y-z)/m$ lies in $[-Y,Y]$. The horizontal slice below the line has length $Y-(Y-z)/m$, so
$$\begin{aligned}
 L(m)&=\int_a^1\left(Y-\frac{Y-z}{m}\right)dY\\
 &=\frac V2+\frac{(1-a)(z-(1+a)/2)}m.
\end{aligned}$$
Since $z>(1+a)/2=2/3$, $L(m)\ge V/2>d$ and $L(m)$ decreases. Consequently $U(m)\ge U(m_a)\ge d$.
This also supplies the bound on $L(m_a)$ used in the intermediate case, whereas the intermediate case gives $U(m_b)\ge d$ used in the first case.

Thus every halfplane through $q_*$ cuts off area at least $d$. There are three cuts of area exactly $d$: the lower halfplane of $Y=z$ and the upper halfplanes of $Y=z\pm m_*X$.
The normalized minimum is
$$
 D_P(q_*)=\frac dV=\frac{z^2-1/9}{8/9}
 =\frac{1+\sqrt3}{6}.
$$

### Strict global maximality.

The same three active cuts prove uniqueness without any general uniqueness theorem. Let $q=(X_0,Y_0)\ne q_*$. If $Y_0<z$, the area below the horizontal line $Y=Y_0$ is strictly less than $d$, because the slab between it and $Y=z$ removes an open subset of $P$.
If $Y_0\ge z$, choose slope $m=-m_*$ when $X_0>0$, $m=m_*$ when $X_0<0$, and either when $X_0=0$. The line through $q$ is
$$
 Y=Y_0-mX_0+mX,\qquad Y_0-mX_0=Y_0+m_*|X_0|>z.
$$
The upper halfplane has been translated strictly upward from an active cut through $q_*$. Since the original active line meets the interior of $P$, this translation removes a positive-area open subset of its cut. The new upper halfplane therefore has area strictly less than $d$.
In every case $D_P(q)<D_P(q_*)$. The maximizer is unique and irrational, making the conditional rational bit-size question moot.

## Related Work

Braß, Heinrich-Litan and Morin [(2003)](https://cglab.ca/~morin/publications/facility/center-submitted.pdf) study the same planar center of area and obtain a real-RAM algorithm using hyperbolic arcs in the decision problem. Earlier combinatorial and numerical algorithms for the same point are due to Díaz and O'Rourke [(1994)](https://doi.org/10.1007/BF01910633); neither the assertion of an exact real-arithmetic algorithm nor the availability of arbitrarily precise numerical approximations implies rationality of the optimizer. Brandenburg, De Loera and Meroni [Theorem 1.4 (2026)](https://arxiv.org/pdf/2607.02400v1#page=4) give semialgebraic algorithms for the set of centerpoints at the prescribed depth threshold $1/(d+1)$, not the set of deepest points. The trapezoid above resolves precisely the rationality question for the maximizer posed by Basu and Oertel. It does not concern the different mixed-integer-volume conjecture, general uniqueness of centerpoints, or the possibility of rational approximate centerpoints.

## AI Usage

OpenAI Dot developed the explicit counterexample and proof, located the original formulation and investigated related literature.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the full mathematical proof, the exact primary question and a scoped priority search. No human review or formal verification is claimed.
