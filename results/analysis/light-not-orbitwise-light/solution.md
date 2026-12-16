# A light group that is not orbitwise light (2018)

Alexey Kravatskiy · SLOP: Solving Small and Large Open Problems

Antunes, Ferenczi, Grivaux and Rosendal already used coordinate sign changes and shrinking rotations for groups that are not light ([Proposition 4.3 and Theorem 4.6](https://arxiv.org/pdf/1711.03482v1#page=7)). Here a separate shift action isolates the identity in the weak operator topology.

## Abstract

An infinite cyclic group of isometries on a separable real Banach space can be light without being orbitwise light. There is also a countable locally finite abelian example on the space $c$ with its usual norm. This answers [Remark 2.4 of Antunes, Ferenczi, Grivaux and Rosendal](https://arxiv.org/pdf/1711.03482v2#page=5).

A group is *light* if its weak and strong operator topologies agree. It is *orbitwise light* if the weak and norm topologies agree on each of its orbits. [Megrelishvili, §8](https://u.cs.biu.ac.il/~megereli/RN.pdf#page=26) observed that orbitwise lightness implies lightness. The converse was asked in [the published Remark 2.4](https://msp.org/pjm/2019/301-1/pjm-v301-n1-p03-p.pdf#page=8).

For a countable set $I$ and finite-dimensional real normed space $E$, let $c(I;E)$ denote the space of bounded $E$-valued families with a common limit outside finite sets, equipped with the supremum norm. A bounded sequence in its zero-limit subspace $c_0(I;E)$ that tends to zero coordinatewise is weakly null in $c(I;E)$: each functional restricts to one with absolutely summable $E^*$-valued coordinates on $c_0(I;E)$.

## An infinite cyclic example

**Theorem 1.** On $c(\mathbb N\sqcup\mathbb Z;\mathbb R^2)$ there is an infinite cyclic group of surjective linear isometries that is light but not orbitwise light.

Use disjoint positive-integer coordinates and integer coordinates. Let $T$ act in positive-integer coordinate $j$ by Euclidean rotation through angle $\pi 2^{-j}$, and in the integer block by $(Tu)_k=u_{k-1}$. The rotations tend to the identity and the shift is a permutation, so $T$ and its inverse preserve the common limit and the supremum norm.

Take $e=(1,0)$ and $v$ supported at integer coordinate $0$ with value $e$. The coefficient $\langle (T^n v)_0,e\rangle$ equals $1$ precisely for $n=0$. Thus the weak operator topology on $\langle T\rangle$ is discrete, by translation from the identity, and the group is light.

Let $\mathbf e$ be the constant family with value $e$. Then $T^{2^k}\mathbf e-\mathbf e$ vanishes on the shift block, has common limit zero, is bounded by $2$, and vanishes eventually at each fixed rotation coordinate $j$ because $2^{k-j}\pi$ is a multiple of $2\pi$ for $k>j$. Hence $T^{2^k}\mathbf e\rightharpoonup\mathbf e$. Its distance from $\mathbf e$ is $2$ for every $k$, as seen at rotation coordinate $k$. This orbit is not light.

## A locally finite example on the usual $c$

**Theorem 2.** The real space $c$ with its usual norm has a countable locally finite abelian isometry group that is light but not orbitwise light.

Write $D=\bigoplus_{j\ge1}\mathbb Z/2\mathbb Z$ additively and identify $c$ with $c(\mathbb N\sqcup D;\mathbb R)$ by a bijection of coordinates. Define $T_a$ for $a\in D$ by $(T_a u)_j=(-1)^{a_j}u_j$ in the first block and $(T_a u)_d=u_{d-a}$ in the second. The sign change is finite and the second map permutes coordinates, so these are surjective isometries forming a group. For $v$ supported at $0\in D$ with value $1$, the $0$-coordinate of $T_av$ is $1$ only at $a=0$. This isolates the identity weakly as an operator.

For $a^{(j)}$ with only the $j$-th bit nonzero, $T_{a^{(j)}}\mathbf 1-\mathbf 1$ is supported at $j$ in the first block with value $-2$. It converges weakly to zero and has norm $2$. Thus the group is not orbitwise light.

## AI Usage

OpenAI Dot using GPT-6.3 Astra Max helped develop the examples, check the references, and prepare the manuscript.
