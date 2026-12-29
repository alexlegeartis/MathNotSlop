# A topologically exact hyperspace map from a proper relation

## Question and theorem

Nagar and Sharma, [*Combined dynamics on hyperspaces*, 2011, p. 408, Question 2.3.5](http://topology.nipissingu.ca/tp/reprints/v38/tp38022.pdf#page=11), ask whether a map induced on a hyperspace by a proper finite union of continuous self-maps can be transitive, weakly mixing or topologically mixing. We prove that it can even be topologically exact and have dense periodic points.

Let $X=\{0,1,2\}^{\mathbb N_0}$ with product topology, and let $\tau$ swap $0,1$ while fixing $2$. Put
$$
f(x_0,x_1,\ldots)=(x_1,x_2,\ldots),\qquad
g(x_0,x_1,\ldots)=
\begin{cases}
(\tau(x_1),x_2,\ldots),&x_0=2,\\
(x_1,x_2,\ldots),&x_0\ne2.
\end{cases}
$$
Each map restricts to a homeomorphism onto $X$ on each of the three clopen cylinders determined by $x_0$. Thus both maps are continuous, open, exactly three-to-one surjections. They are distinct at $(2,0,0,\ldots)$. At $(0,2,0,0,\ldots)$, $f\circ g$ gives $(0,0,\ldots)$ and $g\circ f$ gives $(1,0,\ldots)$; hence the maps do not commute.

Define $F(x)=\{f(x),g(x)\}$. On the space $\mathcal K(X)$ of nonempty compact subsets with the Hausdorff metric, define $H(A)=f(A)\cup g(A)$. The map is continuous by uniform continuity of both generators and
$$
d_H(H(A),H(B))\le\max\{d_H(f(A),f(B)),d_H(g(A),g(B))\}.
$$
By induction, $H^n(A)=\bigcup_{x\in A}F^n(x)$, where $F^n(x)$ is the set of images under all length-$n$ words in $f,g$.

## Synchronization

For all $n\ge1$,
$$
F^n(x)=
\begin{cases}
\{(x_n,x_{n+1},\ldots),(\tau(x_n),x_{n+1},\ldots)\},
&x_{n-1}=2,\\
\{(x_n,x_{n+1},\ldots)\},&x_{n-1}\ne2.
\end{cases}
$$
The formula for $n=1$ is the definition. At time $n$, any possible difference between the words' outcomes is confined to coordinate $0$. The marker condition is unchanged by $\tau$, so this coordinate is $2$ precisely when $x_n=2$. At the next step it is discarded. The only possible new change is a toggle of the next symbol if this marker condition holds. Both choices occur, proving the formula inductively.

## Topological exactness

Let $\mathcal U\subseteq\mathcal K(X)$ be nonempty open. It includes a nonempty basic Vietoris open
$$
\langle U_1,\ldots,U_r\rangle=\left\{A\in\mathcal K(X): A\subseteq\bigcup_i U_i,\ A\cap U_i\ne\varnothing\ \forall i\right\},
$$
where the $U_i$ are nonempty open subsets of $X$. Choose prefix cylinders $[u_i]\subseteq U_i$. For every $n>\max_i|u_i|$, extend each $u_i$ to a word $w_i$ of length $n$ ending in $0$.

For arbitrary $B\in\mathcal K(X)$, set
$$
A_B=\bigcup_i \{w_i y:y\in B\}.
$$
Concatenation is continuous, so this is compact and nonempty. Every constituent lies in $[u_i]$, and each contributes a point. Hence $A_B\in\mathcal U$.

The synchronization identity gives $F^n(w_i y)=\{y\}$ for every $i,y$, because the last symbol of $w_i$ is $0$. Therefore $H^n(A_B)=B$. For all sufficiently large $n$, $H^n(\mathcal U)=\mathcal K(X)$. This implies topological exactness, topological mixing, weak mixing and transitivity. Concatenation using one source cylinder and one target tail also proves directly the super-topological mixing of $F$ in the original definition.

## Dense periodic points

Use $w_i$ as above and let $x^{(i)}=w_i w_i w_i\cdots$. The finite nonempty set $A=\{x^{(i)}:1\le i\le r\}$ belongs to the given Vietoris open. The same identity yields $F^n(x^{(i)})=\{x^{(i)}\}$, so $H^n(A)=A$. Such periodic points occur in every nonempty open set. This is dense periodicity of the **induced map**, not merely periodicity in the existential sense of the relation.

## Related Work

The standard prefix concatenation and repetition already establish exactness and dense periodic points for the induced ordinary shift in Sharma–Nagar, [arXiv:1702.02728v2](https://arxiv.org/pdf/1702.02728v2#page=3), §3.1, Propositions 3.1 and 3.2. The new ingredient is that the marker condition synchronizes every word in two distinct maps. Sharma's [2016 commuting-family results](https://doi.org/10.4995/agt.2016.4154), Propositions 2.3, 2.7 and Corollary 2.6, remain valid. The construction instead refutes his expectation for noncommuting families, explicitly left open in Remark 2.15, p. 102, and Conclusion, p. 103.

Haase's earlier [*Chaotic maps in hyperspaces*](https://www.researchgate.net/publication/254212606_Chaotic_maps_in_hyperspace), Real Analysis Exchange 21(2), 1995–96, 689–695, uses partial inverse IFS branches under the open set condition; these are not total self-maps and the point relation is single-valued on a dense set of unique addresses. Di Lena (2020), [DOI 10.1016/j.ic.2020.104532](https://doi.org/10.1016/j.ic.2020.104532), concerns nondeterministic cellular automata and ordinary branch-hit transitivity, not the induced hyperspace mixing in the question.

The proof answers one original group, Question 2.3.5, fully. Exactness and the later dense-periodicity expectation are accompanying strengthenings, not additional historical counts. The separate characterization Question 2.2.3 is not claimed solved.

## AI Usage

OpenAI Dot developed the construction and proof, checked the original question and related literature, and prepared this note.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the original source, all-word synchronization, induced hyperspace dynamics and related work. No formal verification is claimed.
