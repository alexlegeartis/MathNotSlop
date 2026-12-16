# The Gurariĭ isometry group is not light (2017)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

## Abstract

For every unit vector in the real Gurariĭ space, there is a sequence of surjective linear isometries converging to the identity in the weak operator topology while moving that vector by distances tending to $2$. This answers [Question 8.5 of Antunes, Ferenczi, Grivaux and Rosendal](https://arxiv.org/pdf/1711.03482v1#page=16).

The weak and strong operator topologies on a group of linear isometries are the topologies of pointwise weak convergence and pointwise norm convergence, respectively. The group is *light* when these topologies agree.

**Theorem.** Let $\mathbb G$ be the real Gurariĭ space and $x\in\mathbb G$ have norm $1$. There are surjective linear isometries $T_n:\mathbb G\to\mathbb G$ such that $T_ny\rightharpoonup y$ for every $y\in\mathbb G$, while $\|T_nx-x\|\to2$.

## Proof

We use the [defining extension property of $\mathbb G$](https://arxiv.org/pdf/1110.0903#page=1) and [Kubiś–Solecki, Theorem 1.1](https://arxiv.org/pdf/1110.0903#page=2). The former gives a linear $\varepsilon$-isometry $J:F\to\mathbb G$ extending any isometric embedding of a subspace of a finite-dimensional space $F$. Here $\varepsilon$-isometry means that the norms of unit vectors lie strictly between $(1+\varepsilon)^{-1}$ and $1+\varepsilon$. The latter states that a linear $\varepsilon$-isometry $f:E\to\mathbb G$ on a finite-dimensional subspace $E\subset\mathbb G$ satisfies $\|T|_E-f\|<\varepsilon$ for some surjective linear isometry $T$ of $\mathbb G$.

Fix a norm-one functional $\varphi$ on $\mathbb G$ with $\varphi(x)=1$. Let $(v_n)$ be a dense sequence in $\mathbb G$, and choose $0<\varepsilon_n<1$ with $\sum_n\varepsilon_n<\infty$. At stage $n$, let $E_n$ be the span of $x,v_1,\ldots,v_n$ and vectors $w_1,\ldots,w_{n-1}$ already constructed in $\ker\varphi$.

Put $F=E_n\oplus_\infty\ell_\infty^N$. The map $i:E_n\to F$ given by $i(e)=(e,\varphi(e)\mathbf 1_N)$ is isometric. By the extension property, choose a linear $\varepsilon_n$-isometry $J:F\to\mathbb G$ with $Ji(e)=e$ for $e\in E_n$. Write $e_j$ for the $j$-th coordinate vector of $\ell_\infty^N$. The bound $\|J\|\leq1+\varepsilon_n$ gives

$$
\sum_{j=1}^N|\varphi(J(0,e_j))|\leq1+\varepsilon_n,
$$

by choosing signs in the unit ball of $\ell_\infty^N$. Take $N>(1+\varepsilon_n)/\varepsilon_n$, then choose $j$ so that $z_n=J(0,e_j)$ satisfies $|\varphi(z_n)|\leq\varepsilon_n$. Set $w_n=z_n-\varphi(z_n)x$.

Flipping that coordinate gives a second isometric embedding $e\mapsto(e,\varphi(e)(\mathbf1_N-2e_j))$. Its composition with $J$ is the $\varepsilon_n$-isometry $e\mapsto e-2\varphi(e)z_n$. By homogeneity there is a surjective linear isometry $T_n$ with

$$
\|T_ne-e+2\varphi(e)z_n\|\leq\varepsilon_n\|e\|
\qquad(e\in E_n).\tag{1}
$$

For $e$ in the span of $w_1,\ldots,w_{n-1}$ we have $i(e)=(e,0)$. Hence for any scalar $a$,

$$
\|e+a w_n\|\leq(1+\varepsilon_n)\max(\|e\|,|a|)+\varepsilon_n|a|
\leq(1+2\varepsilon_n)\max(\|e\|,|a|).
$$

Iteration bounds the norm of every finite sum $\sum_n a_n w_n$ by $\bigl(\prod_n(1+2\varepsilon_n)\bigr)\max_n|a_n|$. Applying a continuous functional and choosing signs gives absolute scalar summability, in particular $w_n\rightharpoonup0$. Since $\|w_n-z_n\|\leq\varepsilon_n$, also $z_n\rightharpoonup0$. Formula (1) now implies $T_ne\rightharpoonup e$ on the dense union of the $E_n$, and then on $\mathbb G$, as $\|T_n\|=1$.

Finally $\|z_n\|\geq(1+\varepsilon_n)^{-1}$, so

$$
2\geq\|T_nx-x\|\geq 2(1+\varepsilon_n)^{-1}-\varepsilon_n\longrightarrow2.
$$

In particular, for any fixed unit vector, the supremum of its displacement over each weak-operator neighborhood of the identity is $2$.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the proof, check references, and prepare the manuscript.

## References

L. Antunes, V. Ferenczi, S. Grivaux and C. Rosendal, [Light groups of isomorphisms of Banach spaces and invariant LUR renormings](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=24), Pacific J. Math. **301** (2019), 31–54. First preprint 2017.

W. Kubiś and S. Solecki, [A proof of uniqueness of the Gurariĭ space](https://arxiv.org/pdf/1110.0903#page=2), Israel J. Math. **195** (2013), 449–456.
