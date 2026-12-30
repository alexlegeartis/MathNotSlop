# The lower envelope of the eventwise L1 distortion model (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

## Statement

Montes, Miranda, and Destercke (2020), [Appendix B.3, p. 36 of the authors' manuscript](https://bellman.ciencias.uniovi.es/~emiranda/Distortion_part_2-web.pdf#page=36), ask for a closed expression for the lower event probability at large radii. Their distance on a finite space is


$$
d(p,q)=\sum_{B\subseteq X}|p(B)-q(B)|,
$$


where the sum runs over all events. We give a finite formula for


$$
L_\delta(A)=\min\{q(A):q\text{ is a probability distribution},\ d(p,q)\le\delta\}
$$


for all $\delta\ge0$. The cases $A=\varnothing$, $A=X$, or $p(A)=0$ for a proper event have lower probabilities $0,1,0$, respectively.

Assume $A=\{1,\ldots,k\}$ with $1\le k<n=|X|$, put $l=n-k$, and sort the atom masses in $A$ as $0\le a_1\le\cdots\le a_k$. Let $P=p(A)>0$.

## Optimal mass transfer

For any prescribed decrease $0\le t\le P$, choose $\lambda\in[0,a_k]$ with $\sum_i\min(a_i,\lambda)=t$ and set


$$
z_i^*(t)=
\begin{cases}
-\min(a_i,\lambda),& i\in A,\\
t/l,&i\notin A .
\end{cases}
$$


Then $p+z^*(t)$ is a probability distribution with event mass $P-t$.

Write $D(z)=\sum_{B\subseteq X}|\sum_{i\in B}z_i|$. It is convex and invariant under permutations. Consider a feasible change $z=q-p$ with the prescribed event mass. If $z_i<z_i^*$ in $A$, feasibility forces $z_i^*=-\lambda$. Since the block sums agree there is some $z_j>z_j^*\ge-\lambda$ in $A$. Transfer $\epsilon=\min(z_i^*-z_i,z_j-z_j^*)$ from $j$ to $i$. The new pair satisfies $z_i+\epsilon\le-\lambda\le z_j-\epsilon$ and is a convex combination of the old pair and its transposition. The transfer cannot increase $D$, preserves feasibility, and removes at least one deviation. Repeat within $A$, and then within its complement with common target $t/l$. The resulting vector is $z^*(t)$.

Thus $F(t)=D(z^*(t))$ is the minimum distance for a decrease of $t$. Convex combinations of feasible optimizers show that $F$ is convex; $F(0)=0$ and $F(t)\ge2t$ from the two terms for $A$ and its complement. For $0\le r<t\le P$, convexity implies $F(r)\le(r/t)F(t)<F(t)$; hence $F$ is strictly increasing.

## Explicit formula

Put $a_0=0$, $S_j=\sum_{i=1}^j a_i$, $b_j=S_j+(k-j)a_j$. On $[b_j,b_{j+1}]$, $0\le j<k$, the first $j$ atom decrements are capped at their masses and the remaining ones equal $(t-S_j)/(k-j)$. Grouping events according to their capped subset $C\subseteq\{1,\dots,j\}$, number $u$ of uncapped atoms, and number $v$ of complementary atoms gives


$$
F(t)=\sum_{C\subseteq\{1,\ldots,j\}}
\sum_{u=0}^{k-j}\sum_{v=0}^l
\binom{k-j}{u}\binom{l}{v}
|M_{j,u,v}t+N_{j,C,u}|,
$$


where $M_{j,u,v}=v/l-u/(k-j)$ and $N_{j,C,u}=uS_j/(k-j)-\sum_{i\in C}a_i$.

Let $0=\tau_0<\cdots<\tau_s=P$ be the sorted distinct points comprising the $b_j$ and each root $-N/M$ with $M\ne0$ lying strictly within its corresponding interval. Set $e_r=F(\tau_r)$ using the displayed sum. Then $F$ is continuous and linear between adjacent points, and the $e_r$ strictly increase. The desired lower probability is


$$
\boxed{L_\delta(A)=P-\sum_{r=0}^{s-1}
(\tau_{r+1}-\tau_r)
\frac{\min\{\max(\delta-e_r,0),e_{r+1}-e_r\}}{e_{r+1}-e_r}.}
$$


Each term is the length of the part of that linear segment for which $F(t)\le\delta$. The total is the largest feasible decrease, and the minimizing distribution is $p+z^*(P-L_\delta(A))$.

The formula uses only explicit finite sums, sorting, and arithmetic, including at zero masses or repeated capacities. There are $N=(l+1)(3\cdot2^k-k-3)$ grouped affine terms over the intervals. Coefficient generation, root sorting and a slope sweep require $O(n^2+N\log(N+1))$ arithmetic and comparison operations; this is not a bit-complexity bound. 

## Prior formula and example

For $0\le t\le ka_1$, all decreases equal $t/k$, and $F(t)=\varphi(n,k)t$, with exactly the coefficient $\varphi(n,k)$ from equation (16) in Montes, Miranda, and Destercke (2020). Their Theorem 11 proof already uses uncapped equal redistribution. The new portion is capped redistribution after atom masses are exhausted and explicit inversion at arbitrary radii.

In their Example 9, $p=(3/20,1/5,3/10,7/20)$ and $A=\{1,2\}$. The function is $F(t)=6t$ for $0\le t\le3/10$, and $F(t)=8t-3/5$ for $3/10\le t\le7/20$. At $\delta=21/10$, the exact lower event probability is $1/80$ rather than the clipped value zero. Destercke, Montes, and Miranda (2022), Section 8, equation (31), still uses the small-radius formula, and the authors point out that event lower probabilities need not determine the whole credal set.

The lower probability is vacuous on proper events exactly when $\delta\ge2^{n-1}(1-\min_i p_i)$: each point mass must be feasible (test the complement of a singleton) and suffices; its distance is $2^{n-1}(1-p_i)$ by counting subsets. This companion sharpens the original sufficient bound. We address event probabilities, not arbitrary gambles or the separate extreme-point question.

## References

- I. Montes, E. Miranda, and S. Destercke. Unifying neighbourhood and distortion models: part II – new models and synthesis. *International Journal of General Systems* 49 (2020), 636–674. [DOI](https://doi.org/10.1080/03081079.2020.1778683); [authors' manuscript, Appendix B.3](https://bellman.ciencias.uniovi.es/~emiranda/Distortion_part_2-web.pdf#page=36).
- S. Destercke, I. Montes, and E. Miranda. Processing distortion models: A comparative study. *International Journal of Approximate Reasoning* 145 (2022), 91–120. [DOI](https://doi.org/10.1016/j.ijar.2022.03.007); [authors' manuscript, Section 8](https://bellman.ciencias.uniovi.es/~emiranda/merging-distortion.pdf#page=34).

## AI Usage

OpenAI Dot carried out the mathematical investigation.

## AI Reviewers

A separate OpenAI Dot research agent checked the question, proof, example, and prior results.
