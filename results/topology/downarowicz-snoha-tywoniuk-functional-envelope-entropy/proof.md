# The entropy of functional envelopes on compact zero-dimensional spaces (2015)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every continuous self-map of a compact zero-dimensional metric space, the uniform functional envelope has zero topological entropy exactly when the iterates of the original map are equicontinuous, and infinite entropy otherwise. A compact family of locally constant maps suffices to prove the infinite-entropy alternative. This extends the previously established homeomorphism theorem to arbitrary continuous self-maps.

## Original question

Let $(X,d)$ be a nonempty compact metric space and let $T:X\to X$ be continuous. The functional envelope is the system on $C(X,X)$, the space of continuous self-maps of $X$, given by left composition:

$$F_T(f)=T\circ f,\qquad d_\infty(f,g)=\sup_{x\in X}d(f(x),g(x)).$$

For a homeomorphism of a compact zero-dimensional metric space, Downarowicz, Snoha and Tywoniuk ([Theorem 2](https://d-nb.info/1127778668/34#page=7)) established that the entropies of the functional envelopes on continuous self-maps and on self-homeomorphisms are both zero or both infinite, with zero occurring precisely when $T$ is equicontinuous. Their next question was:

> Is an analogous theorem true for continuous non-invertible self-maps $T$ on compact zero-dimensional spaces and the functional envelope $(C(X,X),F_T)$?

[Downarowicz, Snoha and Tywoniuk, Question 1, p. 250 (2015)](https://d-nb.info/1127778668/34#page=8).

We use their uniform metric and Bowen–Dinaburg definition of entropy. For a continuous map $S:Z\to Z$ of a metric space $(Z,\rho)$, let

$$\rho_n(z,w)=\max_{0\le j<n}\rho(S^jz,S^jw).$$

For a nonempty compact subset $K\subseteq Z$, write $\operatorname{sep}(n,\varepsilon;K)$ for the largest cardinality of a subset of $K$ on which distinct points are at $\rho_n$-distance greater than $\varepsilon$. Then

$$h(S)=\sup_{K\subseteq Z\ \mathrm{compact}}\lim_{\varepsilon\downarrow0}\limsup_{n\to\infty}\frac1n\log\operatorname{sep}(n,\varepsilon;K).$$

The supremum is over nonempty compact sets, with no invariance requirement. We do not use the Hausdorff metric on graphs of maps.

## Result and proof

**Theorem.** Let $X$ be a nonempty compact zero-dimensional metric space and let $T:X\to X$ be continuous. The entropy of its uniform functional envelope satisfies

$$h(F_T)=\begin{cases}0,&\{T^j:j\ge0\}\text{ is equicontinuous},\\+\infty,&\text{otherwise}.\end{cases}$$

Neither surjectivity nor injectivity of $T$ is required.

*Proof.* Suppose first that the iterates of $T$ are equicontinuous. Given $\varepsilon>0$, choose $\delta>0$ such that $d(a,b)<\delta$ implies $d(T^ja,T^jb)<\varepsilon/2$ for all $j\ge0$. Consequently $d_\infty(f,g)<\delta$ implies $d_\infty(F_T^jf,F_T^jg)\le\varepsilon/2$ for all $j$. A compact set $K\subseteq C(X,X)$ is covered by finitely many uniform balls of radius $\delta/3$. An $(n,\varepsilon)$-separated subset of $K$ has at most one element in each such ball, for every $n$. Thus the separation count is bounded independently of $n$, and $h(F_T)=0$.

Now suppose the iterates are not equicontinuous. Since $X$ is compact, there exist $\varepsilon>0$, pairs $a_k,b_k\in X$ with $d(a_k,b_k)\to0$, and integers $j_k\ge0$ such that

$$d(T^{j_k}a_k,T^{j_k}b_k)>\varepsilon.$$

Every finite family of iterates is uniformly equicontinuous on $X$, so $j_k\to\infty$. Passing to a subsequence, we may assume that $a_k$ and $b_k$ converge to the same point $x_*\in X$. The space $X$ is infinite, since every self-map of a finite metric space is equicontinuous.

An infinite compact zero-dimensional metric space can be partitioned into any prescribed finite number of nonempty clopen sets (sets that are both closed and open). Indeed, choose the requisite number of distinct points, take disjoint clopen neighborhoods of them using the clopen base, and merge the clopen complement into the first neighborhood.

Put $n_k=j_k+1$ and $m_k=kn_k$. Choose a clopen partition $P_{k,1},\dots,P_{k,m_k}$ of $X$ into $m_k$ nonempty sets. For each binary vector $\omega\in\{0,1\}^{m_k}$ define

$$f_{k,\omega}(u)=\begin{cases}a_k,&u\in P_{k,i},\ \omega_i=0,\\ b_k,&u\in P_{k,i},\ \omega_i=1.\end{cases}$$

The maps are continuous because they are constant on the cells of a finite clopen partition. Let $K_k$ be the family of all these maps. Since $a_k\ne b_k$, it contains $2^{m_k}$ distinct maps. If two binary vectors differ at coordinate $i$, their corresponding maps at any $u\in P_{k,i}$ take the values $a_k,b_k$ in some order. After $j_k$ iterates under $F_T$ these values are more than $\varepsilon$ apart. Thus $K_k$ is $(n_k,\varepsilon)$-separated.

It remains to put these large separated sets into a single compact family. Let $c_*$ be the constant map with value $x_*$ and set

$$K=\{c_*\}\cup\bigcup_{k\ge1}K_k.$$

Since

$$\sup_{f\in K_k}d_\infty(f,c_*)\le\max\{d(a_k,x_*),d(b_k,x_*)\}\longrightarrow0,$$

every open neighborhood of $c_*$ contains all but finitely many of the finite families $K_k$. This proves that $K$ is compact. It follows that

$$\frac1{n_k}\log\operatorname{sep}(n_k,\varepsilon;K)\ge\frac1{n_k}\log |K_k|=k\log 2.$$

Since $n_k\to\infty$, the upper limit is infinite at this fixed separation scale, and $h(F_T)=+\infty$. $\square$

The proof of the infinite-entropy alternative only requires the existence of arbitrarily large finite clopen partitions. In particular, it applies when $X$ has infinitely many connected components, because components and quasicomponents coincide in compact Hausdorff spaces. It does not settle the analogous question in the graph-Hausdorff metric.

## Related Work

The earlier construction of Auslander, Kolyada and Snoha ([Example 6.1, p. 2265](https://doi.org/10.1088/0951-7715/20/9/012)) is particularly close. For the compact countable space $\{0\}\cup\{2^{-n}:n\ge0\}$, they defined a map that moves each nonzero point to the next larger point, with $1$ sent to $0$ and $0$ fixed. Independently choosing function values at isolated points then produces many separated maps in a compact family, proving infinite envelope entropy although the original map has zero entropy. The present argument uses the same independent-choice principle, but applies it to arbitrary compact spaces with sufficiently many clopen cells and to any pair of nearby points that separates under iteration.

[Kolyada and Semikina](https://archive.mpim-bonn.mpg.de/id/eprint/1024/1/preprint_2013_8.pdf#page=8) (Theorem C) proved that functional-envelope entropy is either zero or infinite on Peano continua and compact metric spaces having continuum many connected components. Their entropy multiplication argument presupposes positive envelope entropy. The theorem here establishes the precise criterion for zero entropy on compact zero-dimensional spaces, including countably infinite ones. The original paper ([Theorem 2](https://d-nb.info/1127778668/34#page=7)) establishes this criterion for homeomorphisms by a permutation construction; the locally constant maps used here do not require invertibility.

[Zhong and Lü](https://doi.org/10.1007/s10114-016-6130-y) report infinite uniform-envelope entropy for positively expansive maps on infinite closed subsets of a Cantor set. That is a sufficient condition stronger than failure of equicontinuity. Their published abstract states this result for the positively expansive case. In more recent work, [Gong, Zhang and Zhou](https://doi.org/10.1007/s12346-026-01568-z) study distributional chaos of functional envelopes under weak mixing and shadowing. Their published abstract concerns a distinct dynamical invariant under additional hypotheses. The present theorem concerns the full class of continuous self-maps, rather than these more specialized dynamical hypotheses.

## AI Usage

OpenAI Dot developed the argument and prepared the exposition.

## AI Reviewers

Separate OpenAI Dot agents examined the original question, related literature and proof. An independent reviewer checked the equicontinuity argument, the compact family of locally constant maps and the precise entropy definition and scope.

## References

1. T. Downarowicz, Ľ. Snoha and D. Tywoniuk. Minimal spaces with cyclic group of homeomorphisms. *Journal of Dynamics and Differential Equations*, 29:243–257, 2017 (published online 2015). [DOI](https://doi.org/10.1007/s10884-015-9433-2); [arXiv:1503.03246v1](https://arxiv.org/abs/1503.03246v1).
2. J. Auslander, S. Kolyada and Ľ. Snoha. Functional envelope of a dynamical system. *Nonlinearity*, 20:2245–2269, 2007. [DOI](https://doi.org/10.1088/0951-7715/20/9/012).
3. S. Kolyada and J. Semikina. On topological entropy: when positivity implies $+\infty$. *Proceedings of the American Mathematical Society*, 143:1545–1558, 2015. [DOI](https://doi.org/10.1090/S0002-9939-2014-12282-9).
4. X. F. Zhong and J. Lü. Functional envelope of Cantor spaces. *Acta Mathematica Sinica, English Series*, 33:327–340, 2017. [DOI](https://doi.org/10.1007/s10114-016-6130-y).
5. H. Gong, S. Zhang and X. Zhou. Distributional chaos of functional envelopes on Cantor spaces. *Qualitative Theory of Dynamical Systems*, 25:143, 2026. [DOI](https://doi.org/10.1007/s12346-026-01568-z).
