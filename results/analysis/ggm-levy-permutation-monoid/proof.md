# Proof

Set $D_\pi(n)=\sum_{\pi(k+1)\le n<\pi(k)}k$. Let $S=\{\pi:\sup_n D_\pi(n)/n<\infty\}$ and $G=\{\pi:|\{k:k\le n<\pi(k)\}|/n\to0\}$, the actual definitions of the question. For finite $E\subset\mathbb N$ put $e_k=1_E(k)$ and $V(E)=\sum_{k\ge1}k|e_k-e_{k+1}|$. Telescoping shows that $V(\pi^{-1}[1,n])=n+2D_\pi(n)$. Thus $\pi\in S$ iff $V(\pi^{-1}[1,n])\le C_\pi n$ for all $n$. Because
$$
1_E=\sum_j(e_j-e_{j+1})1_{[1,j]},
$$
the triangle inequality gives $V(\sigma^{-1}E)\le C_\sigma V(E)$ for $\sigma\in S$. Applying to $E=\pi^{-1}[1,n]$ proves closure under composition; the identity is in $S$.

**First permutation.** Let $a_j=j(j-1)+1$, with consecutive blocks $B_j=[a_j,a_j+2j-1]$. List images in each block with even relative offsets first, then odd:
$$
\pi(a_j+r)=a_j+2r,\qquad
\pi(a_j+j+r)=a_j+2r+1,\quad 0\le r<j.
$$
Only one descent per block and no cross-block descents imply $D_\pi(n)\le2n$. Both $\pi$ and its inverse leave blocks invariant, and the outcross count at a cutoff in $B_j$ is at most $2j=o(a_j)$, so both lie in $G$. But the inverse lists relative images $0,j,1,j+1,\ldots,j-1,2j-1$; for cutoff $n=a_j+j-1$, its $j-1$ high-to-low transitions yield $D_{\pi^{-1}}(n)\ge(j-1)a_j$. Thus $\pi^{-1}\notin S$.

**Second permutation.** Swap halves of each dyadic block $[2^j,2^{j+1}-1]$, $j\ge1$, fixing $1$. The involution $\eta$ has one descent per block and $D_\eta(n)\le 3n/2$. At midpoint cutoffs $n=(3/2)2^j-1$ its outcross count equals $2^{j-1}$, so $\eta\notin G$. Thus $S,G$ are incomparable, $S$ is not a group, and $S\cap G$ is a proper submonoid of each, not a group. The largest subgroup within $S$ is $S\cap S^{-1}$ by product closure, also incomparable with $G$ by the same witnesses.

**Analytic characterization.** Let $y_k=k^{-1}\sum_{j\le k}x_j$, $y_0=0$. Every convergent sequence $y\in c$ comes from an arbitrary real sequence $x_k=ky_k-(k-1)y_{k-1}$, not necessarily bounded. Abel summation gives the transformed mean
$$
T_n(y)=n^{-1}\sum_k k(e_k-e_{k+1})y_k,\quad e_k=1_{\pi^{-1}[1,n]}(k).
$$
Its norm on $c$ is $V(E_n)/n$ by testing finite sign vectors; fixed coefficients eventually vanish and their sum is one. Uniform boundedness of these norms implies convergence to $\lim y$ by subtracting that limit and splitting a finite prefix and small tail. Conversely, convergence for every $y\in c$ implies uniform norm boundedness by Banach–Steinhaus. Hence exactly the permutations in $S$ preserve all Cesàro-convergent sequences. For bounded input this criterion is only sufficient: the bounded-preserving group and its proper Lévy subgroup were established by Blümlinger–Obata (1991). The ordinary-density preservation implication was already Giuliano-Antonini–Paštéka (2006), and is not new.