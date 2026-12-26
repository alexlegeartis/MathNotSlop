# Proof

We use the unit circle with probability Haar measure. Put $\Lambda(\alpha,I)=\{n:\{n\alpha\}\in I\}$ and fix irrational $\alpha$, $d\in(0,1)$, and $\varepsilon>0$.

The literal empty-interior question is immediate by removing a countable dense set. We establish the stronger statement that both $S$ and its complement have positive measure in every nonempty interval, with $m(S)>\max(d,1-\varepsilon)$. The same $S$ supports every Riesz sequence $E(\Lambda(\alpha,I))$ with $0<|I|\le d$.

Choose $N\ge2/\sin^2(\pi(1-d)/2)$. Enumerate a countable arc basis $J_i$. Choose compact nowhere dense sets $K_i\subset J_i$ with $0<m(K_i)<2^{-i-1}\min(\varepsilon,1-d)$, avoiding all earlier translates $K_j+k\alpha$ for $|k|\le N-1$. They leave an open subarc of $J_i$, which can be shortened so its first $N$ translates are disjoint by irrationality. Choose a fat Cantor set within that arc. Then $G=\bigcup K_i$ is locally positive, has small measure, and $G,G+\alpha,\ldots,G+(N-1)\alpha$ are pairwise disjoint. Set $S=\mathbb T\setminus G$. If $G$ covered an open $J$ almost everywhere then $m(G\cap(J+\alpha))=0$, contrary to local positivity. Thus both sets are locally positive.

Let $Uf(x)=f(x+\alpha)$ and $\theta_0$ be the complementary arc midpoint of $I$. Define $A=N^{-1/2}\sum_{k=0}^{N-1}e^{-2\pi i k\theta_0}U^k$. Its norm is at most $\sqrt N$. The Fourier multiplier on $\Lambda$ has modulus at most $1/[\sqrt N\sin(\pi(1-d)/2)]\le1/\sqrt2$ by the geometric-sum formula. If $g$ is supported on $G$, orthogonality of its translated copies gives $\|Ag\|_2=\|g\|_2$. Hence for any $f$ supported in frequency on $\Lambda$ and $g=1_Gf$, $h=1_Sf$,
$$
\|f\|_2-\|h\|_2\le\|Ag\|_2\le\|f\|_2/\sqrt2+\sqrt N\|h\|_2.
$$
This gives a lower Riesz bound $[(1-1/\sqrt2)/(1+\sqrt N)]^2$ by Parseval. The upper bound is one.

Conversely, suppose $S$ is contained modulo null sets in closed nowhere dense $C$. Take a nonzero nonnegative smooth $\phi$ supported in $\operatorname{int}I$, with Fourier coefficients $a_k$ and $a_0>0$. The norm-convergent operator $B=\sum_{k\in\mathbb Z}a_kU^k$ has multiplier $\phi(n\alpha)$, hence output Fourier support in $\Lambda$. For each $M$, choose a tiny nonempty open $V_M$ inside the finite dense open intersection $\bigcap_{|k|\le M}((\mathbb T\setminus C)+k\alpha)$ and with all those translates disjoint. Let $g_M=1_{V_M}/\sqrt{m(V_M)}$. The truncated output has norm at least $a_0$ and vanishes on $S$ a.e.; the remaining norm is at most $\sum_{|k|>M}|a_k|\to0$. Thus $\|Bg_M\|_2$ stays positive while $\|1_SBg_M\|_2\to0$, contradicting any lower Riesz bound, which extends from finite combinations to the closed spectral subspace. This proves the claimed distinction.