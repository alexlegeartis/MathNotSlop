# The Cilleruelo–Granville Short-Arc Conjecture

**Alexey Kravatskiy · 8 December 2026**

## Abstract

For every fixed $\eta>0$, any arc of length at most $R^{1-\eta}$ on an origin-centered circle of radius $R$ contains a bounded number of integer lattice points, uniformly in $R$ and the arc. We combine the shared Gaussian-prime support of lattice-point ratios with OpenAI’s truncated Vojta theorem over $\mathbb Q(i)$.

**Theorem.** For every $\eta>0$ there is $C_\eta$ such that an arc of length at most $R^{1-\eta}$ on the origin-centered circle of radius $R$ has at most $C_\eta$ integer lattice points. This is [2, Conjecture 14] and [3, Conjecture 12.1].

## Proof

Set $K=\mathbb Q(i)$ and fix $m$. On $X=(\mathbb P^1_K)^m$, take the reduced normal crossings divisor $D=\sum_j\pi_j^*([0]+[1]+[\infty])$. Then $K_X+D$ is linearly equivalent to the ample line bundle $A=\mathcal O(1,\ldots,1)$, whose absolute height is $\sum_j h(t_j)$ up to a bounded term. Apply OpenAI’s effective truncated Vojta theorem [4, Theorem A] with relative degree bound $r=1$ and rational $\delta>0$. At every $K$-rational point the discriminant term is constant. Absorbing it and the height normalization into $c$, we get a proper closed $Z\supset D$ and the inequality
$$
(1-\delta)\sum_{j=1}^m h(t_j)\le N_D^{(1)}(t)+c,\qquad t\in X(K)\setminus(Z\cup D).
$$
Heights are absolute. The finite-prime term counts each prime meeting the **total** divisor once, with weight $\frac12\log\mathrm N\mathfrak p$. We may bound a counting function excluding a fixed set of primes by the sum over all finite primes. The theorem counts a prime once even at a crossing; this is essential for the shared-prime contribution below.

For $R<1$ the lattice count is trivial. For $R\ge1$ take a point $w\in\mathbb Z[i]$ in the arc, if it is nonempty, and set $n=R^2=|w|^2\in\mathbb N$. Write $T=\{z/w:z\text{ is a lattice point of the arc distinct from }w\}$. These ratios are distinct and avoid $0,1,\infty$. In lowest Gaussian terms write $z/w=u/v$, obtained by dividing $z,w$ by a Gaussian gcd. Since $z\bar z=w\bar w=n$, every prime dividing $uv$ divides $n$. Also $|u|=|v|\le R$ and $h(u/v)=\log|v|$. Chord length is at most arc length, so $\log|u-v|\le h(u/v)-\eta\log R$. For any tuple $t\in T^m$, every prime at which it meets $D$ divides $n$ or one of the nonzero $u_j-v_j$. For any Gaussian integer $a\ne0$, the total weight of its distinct prime divisors is at most $\log|a|=\frac12\log\mathrm N(a)$. Therefore
$$
N_D^{(1)}(t)
 \le 2\log R+\sum_j\log|u_j-v_j|
 \le \sum_j h(t_j)+(2-m\eta)\log R.
$$
Choose $m>2/\eta$ and rational $0<\delta<\eta-2/m$. A point $t\in T^m\setminus Z$ would imply $(m(\eta-\delta)-2)\log R\le c$, using $\sum_j h(t_j)\le m\log R$. Thus for all sufficiently large $R$, $T^m\subset Z$. The dense affine chart $\mathbb A^m$ meets the complement of $Z$, so some nonzero polynomial of finite individual degree $d$ vanishes on $Z$ in that chart. Induction by viewing a polynomial as a polynomial in its last variable shows it cannot vanish on $T^m$ if $|T|>d$. The count on the arc is $|T|+1$; bounded $R$ lie in a fixed finite lattice disk. This proves the theorem.

## Square-frequency consequence

Cilleruelo and Granville [2, Theorem 16] derive the uniform $L^4/L^2$ inequality for square frequencies with roots in $[N,N+N^\alpha]$, for every fixed $\alpha<1$, from the equivalent coordinate-window conjecture. Thus this Fourier consequence is also unconditional. It does not assert the stronger inequality in logarithmically shrinking windows.

## From reduction to proof

The 8 December version assumed Vojta’s truncated-counting conjecture [1]. Theorem A in OpenAI’s 11 December preprint [4] supplies the exact input over the Gaussian field, with no numerical estimate on the additive constant needed for the uniform bound.

## AI Usage

OpenAI Dot developed and checked the argument and drafted the note as part of OpenSmallProblems. Alexey Kravatskiy directs the project and curates its results.

## References

1. P. Vojta. *A more general abc conjecture*. International Mathematics Research Notices 1998, no. 21, 1103–1116. [arXiv:math/9806171](https://arxiv.org/abs/math/9806171).
2. J. Cilleruelo and A. Granville. *Lattice points on circles, squares in arithmetic progressions and sumsets of squares*. [arXiv:math/0608109v1](https://arxiv.org/abs/math/0608109v1), Conjecture 14 and Theorem 16.
3. J. Cilleruelo and A. Granville. *Close lattice points on circles*. Canadian Journal of Mathematics 61 (2009), 1214–1238. [Journal article](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/close-lattice-points-on-circles/E14DBCBF07B4B98FECF3282E2BA672B5), Conjecture 12.1.
4. OpenAI. *Vojta’s conjecture and strong Bombieri–Lang*. Preprint, 11 December 2026, Theorem A and its definition of the truncated count. [Paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
