# Strongly discrete isometry groups without distinguished points (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

## Abstract

We construct a group of linear isometries of a separable Hilbert space that is discrete in the strong operator topology, although every nonzero orbit has no isolated point. This answers a question of Antunes, Ferenczi, Grivaux and Rosendal on reflexive spaces. More generally, the smallest size of a distinguished family for such a Hilbert-space action can be any prescribed integer $r\geq 2$. The construction uses a free product representation in which every nonidentity word has low-rank compression to a fixed $r$-dimensional subspace.

A finite family $x_1,\ldots,x_r$ is *distinguished* for a group $G$ of linear isometries if

$$
\inf_{g\in G\setminus\{I\}}\max_{1\leq i\leq r}\|gx_i-x_i\|>0.
$$

A distinguished point is a distinguished family of size one. Existence of a finite distinguished family is equivalent to discreteness in the strong operator topology (SOT), which is the topology of pointwise norm convergence. Antunes, Ferenczi, Grivaux and Rosendal constructed actions on $c_0$ with smallest distinguished families of any given size $r\geq2$ ([Proposition 6.1](https://arxiv.org/pdf/1711.03482v1#page=13)). They asked whether a reflexive space admits a bounded SOT-discrete group without a distinguished point ([Question 8.3](https://arxiv.org/pdf/1711.03482v1#page=15)). Even a separable Hilbert space does.

**Theorem 1.** Let $\mathbb F=\mathbb R$ or $\mathbb C$ and $r\geq2$. The free product of countably many groups of order two has a faithful representation $\rho$ by surjective $\mathbb F$-linear isometries on a separable infinite-dimensional Hilbert space $H$ with the following properties.

**(i)** There are orthonormal vectors $e_1,\ldots,e_r$ such that $\max_i\|\rho(g)e_i-e_i\|\geq\sqrt{2/r}$ for every $g\ne1$.

**(ii)** For each tuple $(x_1,\ldots,x_{r-1})\in H^{r-1}$ there is a sequence $(g_m)$ of nonidentity group elements such that, for every $i$ and $m\geq1$,

$$
\tfrac34\,2^{-m}\|x_i\|\ \leq\ \|\rho(g_m)x_i-x_i\|
\leq\ \tfrac54\,2^{-m}\|x_i\|.
$$

Thus $r$ is the smallest cardinality of a distinguished family, and every orbit of a nonzero tuple for the diagonal action on $H^{r-1}$ has no isolated point. In particular, the failure of a distinguished point for $r=2$ does not just come from stabilizers: every nonzero vector is approached by genuinely different points of its orbit.

## A free product extension

Write $C_2=\{1,s\}$. For a closed subspace $K$ of a Hilbert space write $P_K$ for the orthogonal projection to it.

**Lemma 2.** Let a countable group $\Gamma$ act on a separable Hilbert space $K$ by surjective linear isometries $\pi(g)$. Let $A$ be any self-adjoint contraction on $K$. There are a separable Hilbert space $K'\supseteq K$ and a representation $\pi'$ of $\Gamma*C_2$ by surjective linear isometries extending $\pi$ on $K$ such that

$$
P_K\pi'(g_0sg_1s\cdots s g_k)|_K
=\pi(g_0)A\pi(g_1)A\cdots A\pi(g_k)\tag{1}
$$

for $k\geq1$ and $g_1,\ldots,g_{k-1}\ne1$. The two endpoint factors may be the identity.

*Proof.* Let $W$ be the set of nonempty reduced words of $\Gamma*C_2$ whose rightmost letter is $s$. Take $K'=K\oplus\ell^2(W;K)$, the orthogonal sum of $K$ and copies $K_w$ indexed by $w\in W$. For $g\in\Gamma$, define $\pi'(g)$ by $\pi(g)$ on $K$ and by the permutation $K_w\to K_{gw}$ on the copies, using their canonical identifications. Left multiplication by $g$ preserves $W$ after reduction: the initial $\Gamma$-letter may be removed, but the final $s$ is not. These operators form a representation of $\Gamma$.

Put $B=(I-A^2)^{1/2}$. On $K\oplus K_s$ let $\pi'(s)$ be

$$
\begin{pmatrix} A&B\\ B&-A\end{pmatrix}.
$$

This self-adjoint block squares to the identity, since $A$ commutes with $B$. On the other copies, set $\pi'(s):K_w\to K_{sw}$ by the canonical identification. Left multiplication by $s$ permutes $W\setminus\{s\}$ involutively, so the operator on $K'$ is an isometric involution. The two actions define a representation of the free product.

For the compression, apply the word from right to left to a vector of $K$. A component that remains in $K$ acquires a factor $\pi(g_j)$ at each $\Gamma$-letter and a factor $A$ at each $s$. A component sent out of $K$ at one of the $s$’s enters $K_s$. If more letters follow, the next nonidentity letter is in $\Gamma$, except that there may be no such letter at the left endpoint. Thus any subsequent nonidentity letters prepend to that copy’s label in reduced form. In particular no subsequent $s$ acts on the copy $K_s$ carrying that component, and it never returns to $K$. This proves (1). All the operators are defined over either field. ◻

This compression identity is a special case of free product dilation for completely positive maps ([Boca, 1991](https://doi.org/10.1016/0022-1236(91)90001-L)). The direct construction above specifies the extension on the same copy of $K$ and applies unchanged over $\mathbb R$.

## Construction of the action

*Proof of Theorem 1.* Start from $H_0=E=\mathbb F^r$ with its orthonormal basis $e_1,\ldots,e_r$ and the trivial action of $G_0=\{1\}$. We construct nested Hilbert spaces $H_n$ and compatible actions of $G_n=G_{n-1}*\langle s_n\rangle$, where $s_n^2=1$.

For each $j$ choose a countable dense set $D_j\subset H_j$ containing $0$ as soon as $H_j$ has been constructed, and enumerate $D_j^{\,r-1}\times\mathbb N_{\geq1}$ starting at index zero. Schedule its $k$-th item at the stage $n$ corresponding to $(j,k)$ in the ordering of pairs of nonnegative integers by $j+k$, breaking ties by $j$ and numbering stages from one. Since $(0,0),\ldots,(j-1,0)$ all precede $(j,k)$, this always gives $j<n$. Every item is therefore used at a stage when its tuple is available.

If the assigned item is $((y_1,\ldots,y_{r-1}),m)$, put $\eta=2^{-m}$ and let $P$ be the orthogonal projection in $H_{n-1}$ onto the span of the $y_i$. Apply Lemma 2 with

$$
A=(1-\eta^2/2)P.
$$

Its rank is at most $r-1$. The construction gives $H_n$ and its $G_n$-action. For each $i$, the formula for the compression of $s_n$ and the isometric property give

$$
\|\rho(s_n)y_i-y_i\|^2
=2\|y_i\|^2-2\operatorname{Re}\langle Ay_i,y_i\rangle
=\eta^2\|y_i\|^2.\tag{2}
$$

These norms persist at every subsequent stage.

Let $H$ be the completion of the increasing union of the $H_n$. It is separable, and already $H_2$ is infinite-dimensional because the set $W$ in its construction is infinite. Each $g\in G=\bigcup_nG_n$ has compatible isometric actions on every sufficiently late stage, extending uniquely to an isometry $\rho(g)$ on $H$. The action of $g^{-1}$ gives the inverse. If $g\neq1$, let $n$ be the least stage with $g\in G_n$. Then the reduced word of $g$ in $G_{n-1}*\langle s_n\rangle$ contains $s_n$. By (1), its compression to $H_{n-1}$ has rank at most $r-1$, and therefore so does $P_E\rho(g)|_E$. In particular $\rho(g)\ne I$. Take a unit vector $v$ in the kernel of that compression. The vectors $\rho(g)v$ and $v$ are orthogonal, so

$$
\sqrt2=\|\rho(g)v-v\|
\leq \sqrt r\,\max_i\|\rho(g)e_i-e_i\|,
$$

where the last step follows by expanding $v$ in the orthonormal basis. This proves the first assertion.

Fix a tuple $(x_1,\ldots,x_{r-1})\in H^{r-1}$ and $m\geq1$. Choose a stage $j$ and a tuple in $D_j^{\,r-1}$ with $y_i=0$ if $x_i=0$ and with $\|y_i-x_i\|\leq 2^{-m}\|x_i\|/16$ otherwise. This is possible by density of the increasing union and density in each stage, using a common stage for the finite list. Let $g_m=s_n$ at the stage assigned this tuple with parameter $m$. From (2) and $\|\rho(g_m)-I\|\leq2$,

$$
\left|\|\rho(g_m)x_i-x_i\|-2^{-m}\|x_i\|\right|
\leq (2+2^{-m})\|x_i-y_i\|
\leq \tfrac{3}{16}\,2^{-m}\|x_i\|.
$$

This gives the stated two-sided bounds. ◻

## Compact perturbations

In this construction every nonidentity element has noncompact displacement $\rho(g)-I$. Choose $n\geq2$ with $g\in G_n$. In the next dilation, $g$ sends the copy labeled $s_{n+1}$ of the infinite-dimensional space $H_n$ to the orthogonal copy labeled $gs_{n+1}$. The restriction of $\rho(g)-I$ to the first copy is $\sqrt2$ times an isometry, so it is not compact. This separates the example from the finite-rank setting of [Question 8.4](https://arxiv.org/pdf/1711.03482v1#page=15).

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check the references, and prepare the manuscript.

## References

L. Antunes, V. Ferenczi, S. Grivaux and C. Rosendal, [Light groups of isomorphisms of Banach spaces and invariant LUR renormings](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=24), Pacific J. Math. **301** (2019), 31–54. Question 8.3 first appeared in [arXiv:1711.03482v1](https://arxiv.org/pdf/1711.03482v1#page=15) (2017).

F. Boca, [Free products of completely positive maps and spectral sets](https://doi.org/10.1016/0022-1236(91)90001-L), J. Funct. Anal. **97** (1991), 251–263.
