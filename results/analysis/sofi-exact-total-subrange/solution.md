# A vector measure with a nonconvex fixed-total subrange (2012)

Alexey Kravatskiy  
Assisted by OpenAI Dot.

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original Question

Let $\nu:\Sigma\to X$ be a nonatomic countably additive vector measure whose range has convex closure. For $p\in X$ define
$$
 R_\nu^p = \{\nu(E): E,Y\in\Sigma,\ E\subseteq Y,\ \nu(Y)=p\}.
$$
[Dai and Feinberg](https://arxiv.org/pdf/1102.2534v1#page=3) proved that this set is compact and convex in finite dimensions. [Sofi, Problem 2.23, p. 1043](https://doi.org/10.2298/FIL1205037S) asks whether convex closure persists in Banach spaces:

> Is it true that $R_\mu^p$ has a convex closure.

The condition $\nu(Y)=p$ is exact and is applied before taking the closure.

## Theorem

There is a nonatomic $\ell_2$-valued vector measure of finite variation on $[0,1]$ such that every restricted range has a compact convex norm closure but $\overline{R_\nu^p}$ is not convex for $p=\nu([0,1])/2$.

## Proof

Write $L=[0,\tfrac12]$, $R=(\tfrac12,1]$, $d=\mathbf 1_L-\mathbf 1_R$, and $q(t)=2-4t$. All integrals below are Lebesgue integrals. Since $\int_0^1 d(t)q(t)\,dt=1$, the functions
$$
 h_n(t)=t^n-c_n q(t),\qquad c_n=\int d(t)t^n\,dt=\frac{2^{-n}-1}{n+1}\qquad(n\ge0)
$$
satisfy $\int d h_n=0$. They are uniformly bounded and $h_0=1$. Put
$$
 Tf=\left(2^{-n-1}\int f h_n\right)_{n\ge0},\qquad \nu(E)=T\mathbf 1_E.
$$
The coordinate tails of the bounded continuous $\ell_2$-valued density $(2^{-n-1}h_n(t))_{n\ge0}$ converge uniformly. Thus $\nu$ is countably additive and has finite variation. Its first coordinate is $\lambda(E)/2$, so it is nonatomic.

The kernel of $T$ is exactly $\mathbb R d$: if $Tf=0$, write $a=\int f q$ and obtain $\int (f-ad)t^n=0$ for every $n$. Polynomials are dense in $L_2([0,1])$, and $f-ad$ is bounded, so $f=ad$ almost everywhere.

For any measurable $Y\subseteq [0,1]$ put $K_Y=\{f\in L_\infty:0\le f\le \mathbf 1_Y\}$. It is convex and weak-star compact. On the unit ball, $T$ is weak-star-to-norm continuous (finite coordinate projections are continuous and the coordinate tails are uniformly small). Therefore $T(K_Y)$ is compact and convex. For every $f\in K_Y$ and every level $j$, select $E_j\subseteq Y$ so that $\lambda(E_j\cap I)=\int_I f$ in each level-$j$ dyadic cell $I$. Atomlessness makes this possible. Since the dyadic step functions are dense in $L_1$, $\mathbf 1_{E_j}\to f$ weak-star and $\nu(E_j)\to Tf$. Consequently
$$
 \overline{\{\nu(E):E\subseteq Y\}}=T(K_Y).
$$

Set $p=\nu(L)=\nu(R)=\nu([0,1])/2$. If $\nu(Y)=p$, the kernel gives $\mathbf 1_Y-\mathbf 1_L=\alpha d$ almost everywhere. An indicator takes only values zero and one, so $\alpha$ is either $0$ or $-1$. Hence $Y$ agrees with either $L$ or $R$ modulo null sets, and
$$
 \overline{R_\nu^p}=T(K_L)\cup T(K_R).
$$
Take proper measurable subsets $A\subset L$, $B\subset R$ with both subsets and both within-half complements of positive measure. The midpoint $T((\mathbf 1_A+\mathbf 1_B)/2)$ cannot be $Tf$ for $f\in K_L$: their preimage difference on $R$ is $-\mathbf 1_B/2$, which is not constant, whereas every element of $\ker T$ is constant on $R$. The same reasoning on $L$ rules out $f\in K_R$. Thus the midpoint of $\nu(A)$ and $\nu(B)$ is outside the closure. $\square$

## Related Work

[Dai and Feinberg, Theorem 2.1](https://arxiv.org/pdf/1102.2534v1#page=3), prove compactness and convexity of the same subrange under nonatomicity in finite dimension.

[Edwards (1987), p. 206](https://doi.org/10.1017/S0017089500006856), following Knowles, uses a stronger hypothesis: all restricted ranges are actually weakly compact and convex. In fact, exact convexity of the restricted ranges already implies convexity of the exact-total subrange. Form the common refinement of the two three-cell partitions corresponding to two points of $R_\nu^p$. Each refined cell $C$ can be split into a subset of measure $\theta\nu(C)$ and its complement; send the pieces to their labels from the first and second partitions respectively. This realizes the convex combination without changing the total $p$. Our counterexample does not meet this stronger hypothesis: $T$ is injective on functions supported in $L$, so the midpoint of $0$ and $\nu(L)$ cannot be attained by a subset of $L$. No priority claim is made.

## AI Usage

OpenAI Dot, using GPT-6.3 Astra with Max reasoning, assisted in finding and writing the counterexample and checking references.

## AI Reviewers

A separate OpenAI Dot review checked the kernel, the compact closures of all restricted ranges, and the exact-total constraint.
