# Closure of the Almost Isometric Hölder Extension Exponents (2005)

Alexey Kravatskiy · [SLOP](https://mathnotslop.github.io/) · December 16, 2026

## Abstract

Lancien and Randrianantoanina asked whether the exponents admitting almost isometric Hölder extension form a closed set, and whether this set is the closure of the exponents admitting isometric extension. We prove closedness for arbitrary metric spaces. We give a bounded countable ultrametric domain for which every exponent in $(0,1]$ admits almost isometric extension but none admits isometric extension. The latter example can have a Banach space as its range.

## 1. The question

For nonempty metric spaces $X,Y$, let $\mathcal A(X,Y)$ consist of the exponents $\alpha\in(0,1]$ such that every $K$-Hölder map of exponent $\alpha$ from a subset of $X$ into $Y$ extends to all of $X$ with constant $K$. Let $\widetilde{\mathcal A}(X,Y)$ consist of the exponents for which such an extension exists with constant $\lambda K$ for every $\lambda>1$. Here $K$-Hölder means $d_Y(f(x),f(y))\le Kd_X(x,y)^\alpha$. Closures are relative to $(0,1]$.

In [Problem 5.1, p. 56](https://matematicas.unex.es/~extracta/Vol-20-1/20J1Masly.pdf#page=6), Lancien and Randrianantoanina ask whether $\widetilde{\mathcal A}(X,Y)$ is closed and, if so, whether it equals $\overline{\mathcal A(X,Y)}$. The first answer is yes for all metric pairs. The second answer is no in the metric setting. In particular, the first answer applies if both spaces are Banach; the counterexample to the second does not have a Banach domain.

## 2. Closedness

**Theorem 1.** For arbitrary metric spaces $X,Y$, the set $\widetilde{\mathcal A}(X,Y)$ is closed in $(0,1]$.

The key step adds one separated layer inside a bounded ball. It does not require the layer or old domain to be countable.

**Lemma 2.** Let $\alpha\in\overline{\widetilde{\mathcal A}(X,Y)}$, let $D\subset X$ be nonempty, and let $f:D\to Y$ be $K$-Hölder of exponent $\alpha$. Fix $o\in D$, $R,\delta>0$, and $c>1$. If $S\subset\overline B_X(o,R)$ is $\delta$-separated and every point of $S$ has distance at least $\delta$ from $D$, then $f$ extends to $D\cup S$ with exponent $\alpha$ and constant $cK$.

*Proof.* Choose $1<\kappa<c$. Take $0<h<\min(\delta,R)$ so small that
$$
\kappa(1+h/\delta)^\alpha+(h/\delta)^\alpha<c,
$$
and take $L>R$ so large that
$$
1+c(R/L)^\alpha<c(1-R/L)^\alpha.
$$
Put $D_L=D\cap\overline B_X(o,L)$ and choose a maximal $h$-separated subset $N$ of $D_L$ containing $o$. Existence follows from Zorn's lemma. Every point of $D_L$ has distance less than $h$ from some point of $N$.

Put $M_\beta=\max_{h\le t\le 2L} t^{\alpha-\beta}$ and $M'_\beta=\max_{h\le t\le 2L} t^{\beta-\alpha}$. Both tend to $1$ as $\beta\to\alpha$. Choose $\beta\in\widetilde{\mathcal A}(X,Y)$ and $\lambda>1$ such that $\lambda M_\beta M'_\beta\le\kappa$. On $N$, the map $f$ is $KM_\beta$-Hölder of exponent $\beta$. Let $F:X\to Y$ be a $\beta$-Hölder extension with constant $\lambda KM_\beta$. In particular,
$$
d_Y(F(u),F(v))\le\kappa Kd_X(u,v)^\alpha
\quad\text{whenever }h\le d_X(u,v)\le 2L.
$$

Keep $f$ on $D$ and give $x\in S$ the value $F(x)$. The preceding estimate covers pairs in $S$. For $x\in S$ and $y\in D_L$, choose $z\in N$ with $d_X(y,z)<h$. Then $\delta\le d_X(x,z)\le R+L$ and
$$
d_Y(F(x),f(y))\le\kappa K(d_X(x,y)+h)^\alpha+Kh^\alpha
\le cK d_X(x,y)^\alpha
$$
since $d_X(x,y)\ge\delta$. This also bounds the distance between $F(x)$ and $f(o)$. For $y\in D\setminus D_L$, put $\rho=d_X(o,y)>L$. The triangle inequality now gives
$$
d_Y(F(x),f(y))
\le K(cR^\alpha+\rho^\alpha)
\le cK(\rho-R)^\alpha
\le cK d_X(x,y)^\alpha.
$$
This covers every pair. $\square$

**Lemma 3.** If $X$ has a nonisolated point and $\widetilde{\mathcal A}(X,Y)$ is nonempty, then $Y$ is complete.

*Proof.* Fix $\beta\in\widetilde{\mathcal A}(X,Y)$ and choose distinct $x_n\to x_*$ in $X$ with $r_n=d_X(x_n,x_*)>0$ and $r_{n+1}\le r_n/2$. If $Y$ is incomplete, thin a Cauchy sequence with no limit in $Y$ to a subsequence $y_n$ with $d_Y(y_n,y_m)\le(r_n/2)^\beta$ for $m>n$. This is possible by choosing each index past the corresponding Cauchy threshold. Then $x_n\mapsto y_n$ is $1$-Hölder of exponent $\beta$, since $d_X(x_n,x_m)\ge r_n/2$ for $m>n$. Any Hölder extension at $x_*$ would force the subsequence, and hence the original Cauchy sequence, to converge in $Y$. $\square$

*Proof of Theorem 1.* Given $\alpha\in\overline{\widetilde{\mathcal A}(X,Y)}$, consider $K$-Hölder data $f:D_0\to Y$ of exponent $\alpha$. Empty data extend by a constant; otherwise fix $o\in D_0$. For $\Lambda>1$, choose $c_n>1$ with $\prod_{n\ge1}c_n\le\Lambda$, for example $c_n=\Lambda^{2^{-n}}$. Choose $S_n$ maximal $2^{-n}$-separated among points of $\overline B_X(o,n)$ at distance at least $2^{-n}$ from $D_{n-1}$, and put $D_n=D_{n-1}\cup S_n$. Lemma 2 extends the preceding map at cost at most $c_n$. Every point of $\overline B_X(o,n)$ has distance at most $2^{-n}$ from $D_n$, by maximality. The union of the domains is dense, and consistency gives a single map on that union with Hölder constant at most $\Lambda K$. If $X$ is discrete its dense subset is all of $X$; otherwise Lemma 3 gives completeness of $Y$, and the extension by continuity preserves the bound. Since $\Lambda>1$ was arbitrary, $\alpha\in\widetilde{\mathcal A}(X,Y)$. $\square$

## 3. Failure of the closure identity

**Theorem 4.** There are complete countable metric spaces $X,Y$ for which $\widetilde{\mathcal A}(X,Y)=(0,1]$ and $\mathcal A(X,Y)=\varnothing$.

*Proof.* Put $r_n=1+2^{-n}$ and let $X=\{o,a_1,a_2,\ldots\}$ have ultrametric
$$
d_X(o,a_n)=r_n,\qquad d_X(a_i,a_j)=\max(r_i,r_j)\quad(i\ne j).
$$
For the almost-extension assertion the target $Y$ may be arbitrary. If the data domain $D$ contains $o$, send every omitted point to $f(o)$. If $D$ is a nonempty set of leaves, choose $a_j\in D$ with $r_j\le(1+\eta)\inf_{a_i\in D}r_i$ and send every omitted point to $f(a_j)$. For $a_i\in D$ and $v\notin D$ one has $d_X(a_j,a_i)\le(1+\eta)r_i\le(1+\eta)d_X(v,a_i)$. Thus the Hölder constant increases by at most $(1+\eta)^\alpha$, and $\eta>0$ can be arbitrarily small.

Take $Y=X\setminus\{o\}$ with its inherited distance. For each $\alpha\in(0,1]$ choose strictly increasing $m_n$ with $r_{m_n}\le r_n^\alpha$, and map $a_n\mapsto a_{m_n}$. The map is $1$-Hölder of exponent $\alpha$. But any candidate value $a_k$ at $o$ would have distance $r_k>r_n^\alpha$ from $a_{m_n}$ for all sufficiently large $n$. This rules out exact extension. Both spaces are uniformly discrete and complete. $\square$

**Proposition 5.** The same failure can occur when the range is a separable real Banach space.

*Proof.* Keep $X$ and put $b_j=1/r_j$. Let $\ell(x)=\sum_j b_j x_j$ on real $\ell_1$ and $Y=\ker\ell$. Let $u_j=e_j/b_j$ and $z_j=(u_j-u_1)/2$, with $e_j$ the $j$-th coordinate vector. Then $z_j\in Y$, and $a_n\mapsto z_{m_n}$ with the same indices as above is $1$-Hölder of exponent $\alpha$, since
$$
\|z_{m_i}-z_{m_j}\|_1=(r_{m_i}+r_{m_j})/2\le\max(r_i,r_j)^\alpha
\quad(i\ne j).
$$
For any possible value $y\in Y$ at $o$ let $v=2y+u_1$. Then $\ell(v)=1$ gives $\|v\|_1>1$ because all $b_j<1$. As $v_{m_n}\to0$ and $r_{m_n}\to1$,
$$
\|y-z_{m_n}\|_1=\tfrac12\|v-u_{m_n}\|_1
\longrightarrow\tfrac12(\|v\|_1+1)>1,
$$
incompatible with the bound $r_n^\alpha\to1$. $\square$

## 4. Related work

- [Lancien–Randrianantoanina, *On the extension of Hölder maps with values in spaces of continuous functions*](https://arxiv.org/abs/math/0405565), Israel J. Math. 147 (2005), 75–92, give Banach pairs with $\mathcal A=(0,1)$ and $\widetilde{\mathcal A}=(0,1]$. This shows failure of exact attainment at $1$, but not failure of the closure identity.
- [Kalton, *Extending Lipschitz maps into $C(K)$-spaces*](https://kaltonmemorial.missouri.edu/assets/docs/isrjm2007.pdf), Israel J. Math. 162 (2007), 275–315, Theorems 5.1–5.2 and Proposition 8.2, gives special-target criteria and proves equality of the exact and almost extension properties at each fixed $0<\alpha<1$ for $c_0$ and for $C(K)$ with $K$ compact metrizable. [Suárez de la Fuente, Corollary 1](https://arxiv.org/abs/2501.13527), Canad. Math. Bull. 60 (2017), 855–860, gives the exact extension threshold for $c_0$.
- [Delpech, *The set of exponents for isomorphic extensions of Hölder maps is not always closed*](https://matematicas.unex.es/~extracta/Vol-23-2/23J2Delp.pdf), Extracta Math. 23 (2008), 131–137, answers a different question: the set allowing any finite loss need not be closed. The layered argument above uses the ability to choose all stage losses arbitrarily close to $1$ and does not assert closedness for a prescribed loss $C>1$.

## AI Usage

Prepared with OpenAI Dot (GPT-6.3 Astra, Max reasoning). The arguments are written as ordinary mathematical proofs.
