# Nonanalytic uniform limits of q-Bernstein polynomials (2016)

## Question

For $q>1$ put $$x_{n,k}=\frac{q^k-1}{q^n-1},\quad
b_{n,k}(x)={n\brack k}_q x^k\!\!\prod_{s=0}^{n-k-1}(1-q^sx),
\quad B_{n,q}f=\sum_{k=0}^n f(x_{n,k})b_{n,k}.$$ Here the coefficients are Gaussian binomials. In her 2016 lecture (Ostrovska 2016), p. 11, Ostrovska asks:

> Is it possible that $B_{n,q}(f;x)$ converges on $[0,1]$ a function without an analytic continuation into any disc $D_R$?

<div class="theorem">

**Theorem 1**. *For every fixed real $q>1$ there exist $f\in C[0,1]$ and $t_j\downarrow0$ with $f(0)=0$, $f(t_j)=\sqrt{t_j}$ and $\|B_{n,q}f-f\|_\infty\to0$. Thus $f$ has no analytic germ at zero.*

</div>

## Inverse coordinates

The polynomials $b_{n,k}$ form a basis by their triangular lowest-degree terms and partition unity. Inverse coordinates of a monomial $x^m$, $m\le n$, are $$c_{n,k}(x^m)=\frac{{k\brack m}_q}{{n\brack m}_q}
=\prod_{i=0}^{m-1}\frac{q^k-q^i}{q^n-q^i}\quad(k\ge m),$$ zero for $k<m$ and one for $m=0$. This follows using the Gaussian-binomial factorial identity $${n\brack k}_q{k\brack m}_q/{n\brack m}_q={n-m\brack k-m}_q$$ and partition of unity at degree $n-m$. For fixed $i<m$ the individual factor differs from $x_{n,k}$ by absolute value $$\frac{(q^i-1)(q^n-q^k)}{(q^n-q^i)(q^n-1)}=O_{q,m}(q^{-n}).$$ The product difference has the same order uniformly, since all factors belong to $[0,1]$. If $k<m$, the node is $O(q^{-n})$. For every fixed polynomial $P$, $$\max_k |c_{n,k}(P)-P(x_{n,k})|\to0. \tag{1}$$ The endpoint coordinates equal endpoint values. If $P$ vanishes to order $M+1$ at zero, its coordinates $k\le M$ vanish.

## The sampling-node collisions

Put $J_q=\{0\}\cup\{q^{-d}:d=0,1,\ldots\}$ and $A=J_q\cup\{x_{n,k}:n\ge1\}$. The accumulation points of samples as $n\to\infty$ belong to $J_q$: either $d=n-k$ tends to infinity, giving $x_{n,k}\le q^{-d}\to0$, or pass to fixed $d$, with limit $q^{-d}$. Thus $A$ is compact countable.

We claim both indices of repeated interior nodes, and indices of interior nodes in $J_q$, have a uniform bound $M(q)$. Suppose $x_{n,k}=x_{n+h,k'}$ is interior, $h>0$. Since the node decreases in $n$ at fixed $k$, necessarily $k'>k$; also $d'=n+h-k'>d=n-k$ because the node increases with $n$ at fixed $d$ and decreases with $d$ at fixed $n$. Hence $$q^{-d}(1-q^{-k})<x_{n,k}<q^{-d'}\le q^{-d-1},$$ so $k$ is bounded. With $j=k'-h<k$, cross-multiplication gives $$q^j-(q^k-1)=q^{-h}+(q^k-1)\frac{1-q^{-h}}{q^n-1}>0.$$ The possible $(k,j)$ are finite, because $q^j>q^k-1>0$. Let $\delta$ be the minimum positive left side, if any. For sufficiently large $n$ the second term on the right is below $\delta/2$, so $q^{-h}\ge\delta/2$. For remaining finitely many $n,k,j$ the right side is $x_{n,k}+(1-x_{n,k})q^{-h}$, strictly decreasing in $h$. Hence $h$ and $k'=h+j$ are bounded. If an interior node equals $q^{-\ell}$, then $\ell>d$ and the same bound on $k$ holds. Setting $j=n-\ell<k$ gives $q^j-(q^k-1)=q^{-\ell}>0$. Finitely many pairs give finitely many such overlaps, called $F$. Enlarge $M$ to bound their indices. The repeated interior nodes $D$ can accumulate only at zero, since their indices are bounded. In particular $Z=D\cup F\cup\{0,1\}$ is closed.

## Exact gluing at all levels

Choose a strictly decreasing sequence $t_j\to0$ outside $A$ and put $E=\{0\}\cup\{t_j\}$. Choose continuous $f_0$ with $f_0|_Z=0$ and $f_0(t_j)=\sqrt{t_j}$ by interpolation on the complement of $E\cup Z$. Let $\epsilon_j>0$ be summable and tend to zero. Suppose $f_{j-1}$ has the prescribed trace and vanishes on $Z$.

Choose a polynomial $P_j$ divisible by $$W(x)=x^{M+1}(1-x)\prod_{a\in F}(x-a)$$ with $\|P_j-f_{j-1}\|_\infty<\epsilon_j$. Such polynomials are dense in the continuous functions vanishing at the finite zero set of $W$: cut off the function near the zeros, approximate the continuous quotient by $W$ using Weierstrass, and multiply back. We do not require $P_j$ itself to vanish on the infinitely many repeated nodes; its early Bernstein coordinates vanish instead.

Choose strictly increasing $N_j\ge\deg P_j$, $N_0=0$, so (1) for $P_j$ has error less than $\epsilon_j$ at all $n\ge N_j$. On the compact set $E\cup Z\cup A$ prescribe $f_j$ as follows:

- retain $f_{j-1}$ on $E$ and all sample nodes of level $n<N_j$;

- set it to zero on $Z$ and to $P_j$ on $J_q$;

- at each node of level $n\ge N_j$, set it to $c_{n,k}(P_j)$.

The assignments are consistent: repeated interior nodes have both indices at most $M$ and new inverse coefficients zero, matching the old zero values. Endpoint and $J_q$ overlap values also agree by divisibility and the overlap bound. Accumulation points of new sample nodes belong to $J_q$, and (1) guarantees continuity there. The finite old levels create no extra accumulation points; $E$ and $Z$ have their prescribed continuous traces. On the compact set the change is bounded by $2\epsilon_j$. Extend it continuously to $[0,1]$ by piecewise linear interpolation on complementary intervals without increasing its bound, and add it to $f_{j-1}$.

By construction $B_{n,q}f_j=P_j$ for every $n\ge N_j$ exactly; we use inverse coefficients rather than the operator norm of the approximation maps. Summability ensures a uniform limit $f$. If $N_j\le n<N_{j+1}$, all later stages leave level $n$ unchanged, so $B_{n,q}f=P_j$. Since $\|P_j-f\|\le\epsilon_j+\|f_{j-1}-f\|\to0$, this is full uniform convergence, not just a subsequence. The prescribed trace yields $f(t_j)/t_j=t_j^{-1/2}\to\infty$, proving the theorem.

## Related work

Ostrovska’s 2010 approximation theorem (Ostrovska 2010) concerns functions with analytic continuation. Ostrovskii and Ostrovska (Ostrovskii and Ostrovska 2010) show that existence of an analytic germ and uniform approximation imply extension to the unit disk. Ostrovska and Özban (Ostrovska and Özban 2012) study convergence sets, including convergence on $J_q$. Earlier examples of convergence to a different function do not establish uniform self-approximation by a nonanalytic function. Our result treats every fixed $q>1$ rather than generic parameters, and does not classify the whole approximation class. Targeted searches found no direct later proof of the 2016 question.

## AI Usage

OpenAI Dot developed the inverse-coordinate gluing and collision bound and reviewed the original and adjacent literature.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the Gaussian-binomial identities, sampling-node collisions, consistency and continuity, and the original source. No human or proof-assistant verification is claimed.

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-kravatskiy2026slop" class="csl-entry">

Kravatskiy, Alexey, and Ivan Oseledets. 2026. “SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale.” <https://mathnotslop.github.io/overview/>.

</div>

<div id="ref-ostrovska2010" class="csl-entry">

Ostrovska, Sofiya. 2010. “On the Approximation of Analytic Functions by the q-Bernstein Polynomials in the Case q\>1.” *Electronic Transactions on Numerical Analysis* 37: 105–12.

</div>

<div id="ref-ostrovska2016" class="csl-entry">

———. 2016. “The q-Bernstein Polynomials: Why q?” <https://tkmd.org/wp/wp-content/uploads/kadinvebilim4/qBernstein_talk_Sofiya.pdf>.

</div>

<div id="ref-ostrovskaozban" class="csl-entry">

Ostrovska, Sofiya, and A. Y. Özban. 2012. “On the Sets of Convergence for Sequences of the q-Bernstein Polynomials with q\>1.” *Abstract and Applied Analysis*, 185948. <https://doi.org/10.1155/2012/185948>.

</div>

<div id="ref-ostrovskii2010" class="csl-entry">

Ostrovskii, Iossif, and Sofiya Ostrovska. 2010. “On the Analyticity of Functions Approximated by Their q-Bernstein Polynomials When q\>1.” *Applied Mathematics and Computation* 217: 65–72. <https://doi.org/10.1016/j.amc.2010.04.020>.

</div>

</div>
