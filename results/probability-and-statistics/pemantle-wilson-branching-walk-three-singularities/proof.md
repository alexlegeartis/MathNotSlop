# Three dominant singularities in a critical killed branching walk (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

The number of absorbed particles in the critical binary nearest-neighbor branching random walk of Pemantle and Wilson has support exactly $\{3k+2:k\ge0\}$. Its probability generating function has radius of convergence one, and its only singularities on the unit circle are the three cube roots of unity. In particular, it is not analytic in any of the global Camembert regions proposed in Exercise 3.4 of the first edition, which is retained as Exercise 3.11 of the second edition. The proof combines the leaf-depth parity of the branching tree with an implicit-function argument on the unit circle.

## Original question

Start a branching random walk at the integer $1$. Each particle at a positive site has two children, each independently stepping right with probability $p$ and left with probability $q=1-p$; particles hitting $0$ are absorbed and have no children. In the critical case $p=(2-\sqrt3)/4$, one has $16pq=1$. Let $X$ count the absorbed particles and let $\phi(z)=\mathbb E z^X$.

> Open problem: Is the generating function $\phi$ from Example 3.4.4 analytic in a Camembert region?

Pemantle and Wilson (2013), [Exercise 3.4, author manuscript p. 70](https://www2.math.upenn.edu/~pemantle/ACSV.pdf#page=84), [Chapter 3](https://doi.org/10.1017/CBO9781139381864.004). The second edition retains the question as [Exercise 3.11, December 2023 author manuscript p. 85](https://www2.math.upenn.edu/~pemantle/papers/ACSV231201.pdf#page=103). Both editions define the relevant global region by

$$
\Delta(R,\varepsilon)=\{z: |z|<R+\varepsilon,\ z\ne R,\
|\arg(z-R)|\ge\pi/2-\varepsilon\},
\qquad 0<\varepsilon<\pi/2.
$$

Here $R$ is the radius of convergence.

## Result and proof

**Theorem.** The support of $X$ is exactly $\{3k+2:k\ge0\}$. The generating function $\phi$ has radius of convergence one and extends holomorphically across every point of the unit circle except the three cube roots of unity, each of which is singular. Consequently $\phi$ is not analytic in any $\Delta(1,\varepsilon)$.

**Proof.** Let $\tau$ be the first time a single nearest-neighbor walk from $1$ reaches $0$. By the Catalan count,

$$
\mathbb P(\tau=2j+1)=C_jp^jq^{j+1},\qquad
C_j=\frac1{j+1}\binom{2j}{j}.
$$

Before the final down step, the $2j$ steps form a Dyck path after shifting height by $1$. Negative drift ensures $\tau<\infty$ almost surely. Since $C_j=O(4^j(j+1)^{-3/2})$ and $16pq=1$, the probability above is $O(4^{-j}(j+1)^{-3/2})$.

Write $L_d$ for the number of particles at positive sites at generation $d$. Summing over all $2^d$ binary addresses yields $\mathbb E L_d=2^d\mathbb P(\tau>d)$. Summing the first-passage bound over $j\ge\lceil d/2\rceil$ gives $\mathbb EL_d=O((d+1)^{-3/2})\to0$. The events $\{L_d>0\}$ decrease; Markov's inequality implies eventual extinction of all live particles almost surely. The whole absorbed tree is finite. Counting first hits by generation and invoking Tonelli's theorem,

$$
a:=\mathbb EX=2q\sum_{j\ge0} C_j(4pq)^j
=4q=\frac1{4p}>1. \tag{1}
$$

We used the Catalan generating function at $4pq=1/4$.

Every leaf of the finite full binary tree is an absorbed particle and thus has odd depth. Splitting a unit mass equally at each binary branch gives $\sum_i2^{-d_i}=1$ for the leaf depths $d_i$. Let $D=\max_i d_i$; it is odd. Multiplying by $2^D$ and reducing modulo three, each term on the left is one because $D-d_i$ is even, and the right side is two. Thus $X\equiv2\pmod3$.

The two immediately absorbed children occur with positive probability $q^2$. Replacing a terminal edge $1\to0$ by a right edge $1\to2$, both subsequent down edges to $1$ and four down edges to $0$ adds three leaves. The resulting finite prescribed tree has positive probability. Iteration gives every $3k+2$, proving the exact support.

The probability series converges uniformly absolutely on the closed disk. Let $\omega=e^{2\pi i/3}$. The support gives

$$
\phi(\omega z)=\omega^2\phi(z),\qquad |z|\le1. \tag{2}
$$

The first-generation decomposition in the source yields

$$
\phi(z)=[qz+p\phi(\phi(z))]^2,\qquad |z|<1. \tag{3}
$$

A particle starting at $2$ first generates particles hitting $1$, whose number has law $X$ by translation. Independently, each then generates a further absorption count with that law. Almost-sure finiteness follows at both stages from the finite-tree argument. The two children of the original particle contribute independently, yielding the square.

Suppose $\phi$ extends holomorphically to a neighborhood of $1$. Its second derivative $b=\phi''(1)$ is then finite and nonnegative by radial limits of the nonnegative coefficient series. Set $G(z)=qz+p\phi(\phi(z))$. From (1) and (3), real radial derivative limits give $G(1)=1$, $G'(1)=a/2$ and $G''(1)=p(a^2+a)b$. Differentiating $\phi=G^2$ twice,

$$
b=\frac{a^2}{2}+2p(a^2+a)b.
$$

As $4pa=1$, it follows that $(1-a)b/2=a^2/2$, contradicting $a>1$ and $b\ge0$. Thus $1$ is singular and the radius is one. By (2), $\omega,\omega^2$ are singular as well.

For $|\zeta|=1$ and $\zeta^3\ne1$, the two positive coefficient terms of degrees two and five have differing arguments. Strict triangle inequality implies $w=\phi(\zeta)$ has $|w|<1$. Equation (3) extends to $\zeta$ by continuity. Define $F(z,u)=u-[qz+p\phi(u)]^2$, holomorphic for $|u|<1$. Since $F(\zeta,w)=0$,

$$
\begin{aligned}
|1-\partial_u F(\zeta,w)|
&=2p|q\zeta+p\phi(w)|\,|\phi'(w)|\\
&\le 2p\sqrt{|w|}\,\phi'(|w|)\\
&\le \tfrac12\sqrt{|w|}<1,
\end{aligned}
$$

where the first inequality uses (3) and nonnegative coefficients, and the last uses (1). Therefore $\partial_u F(\zeta,w)\ne0$. The holomorphic implicit-function theorem gives a holomorphic solution near $\zeta$, unique among solutions near $w$; it agrees with the interior $\phi$ by continuity and (3). Every other unit-circle point is regular.

Finally $\omega$ and $\omega^2$ lie strictly inside every $\Delta(1,\varepsilon)$, since $|\omega^j|=1$ and $|\arg(\omega^j-1)|=5\pi/6$, $j=1,2$. This completes the proof. $\square$

## Related Work

The critical parameter is classical (Aldous 1998; Aldous–Bandyopadhyay 2005, Theorem 29). The functional equation and the first moment were recorded by Pemantle (1999) and in both textbook editions. Pemantle's 1999 notes propose an all-integer local mass asymptotic, using a real-axis expansion (Corollary 3) and coefficient-transfer argument without a period-three qualification. Aldous describes this argument as incomplete. The notes' terminology of total offspring is not identical to the textbook's explicit absorption count.

Addario-Berry and Broutin (2011) prove critical moment results for total living progeny. In the deterministic binary nearest-neighbor model, shifting starting site and killing barrier by one identifies their count with the internal-vertex count $I$ of the finite full binary tree; hence $I=X-1$. Aïdékon's (2010) tail-order theorem and the precise tail estimates of Aïdékon, Hu and Zindy (2013), the latter under a nonlattice hypothesis, concern total progeny. Those tail results do not establish the asserted all-integer local absorption masses or complex continuation of the specific $\phi$.

The support and exact three-singularity characterization settle the stated textbook question. An asymptotic of strictly positive mass for every large integer is impossible. This does not settle local coefficient asymptotics along the allowed progression or $\Delta$-domain analyticity of the period-reduced series $\sum_{k\ge0}\mathbb P(X=3k+2)s^k$.

## AI Usage

OpenAI Dot led the mathematical derivation, literature research and preparation of this note.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the proof, source statements, scope and accessible related literature.

## References

- Robin Pemantle and Mark C. Wilson. [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/CBO9781139381864). Cambridge University Press, 2013.
- Robin Pemantle, Mark C. Wilson and Stephen Melczer. [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/9781108874144), 2nd ed. Cambridge University Press, 2024.
- David Aldous. [A Metropolis-Type Optimization Algorithm on the Infinite Tree](https://doi.org/10.1007/pl00009231). *Algorithmica* 22 (1998), 388–412.
- David J. Aldous and Antar Bandyopadhyay. [A survey of max-type recursive distributional equations](https://doi.org/10.1214/105051605000000142). *Annals of Applied Probability* 15 (2005), 1047–1110.
- Robin Pemantle. [Critical killed branching process tail probabilities](https://www.stat.berkeley.edu/~aldous/Research/OP/pem.pdf). Unpublished notes, 2 June 1999.
- David Aldous. [Power laws and killed branching random walk](https://www.stat.berkeley.edu/users/aldous/Research/OP/brw.html).
- Louigi Addario-Berry and Nicolas Broutin. [Total progeny in killed branching random walk](https://doi.org/10.1007/s00440-010-0299-2). *Probability Theory and Related Fields* 151 (2011), 265–295; [arXiv:0908.1083](https://arxiv.org/abs/0908.1083).
- Elie Aïdékon. [Tail asymptotics for the total progeny of the critical killed branching random walk](https://doi.org/10.1214/ECP.v15-1583). *Electronic Communications in Probability* 15 (2010), 522–533; [arXiv:0911.0877](https://arxiv.org/abs/0911.0877).
- Elie Aïdékon, Yueyun Hu and Olivier Zindy. [The precise tail behavior of the total progeny of a killed branching random walk](https://doi.org/10.1214/13-AOP842). *Annals of Probability* 41 (2013), 3786–3878; [arXiv:1102.5536](https://arxiv.org/abs/1102.5536).
