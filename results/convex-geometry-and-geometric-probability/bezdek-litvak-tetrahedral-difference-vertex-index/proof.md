# The question

For an origin-symmetric convex body $K$ in $\mathbb R^d$, its vertex index is $$\operatorname{vein}(K)=
 \inf\left\{\sum_i\|p_i\|_K:\ K\subseteq\operatorname{conv}\{p_i\}\right\},$$ where the infimum ranges over finite lists, and $\|\cdot\|_K$ is the Minkowski gauge. Bezdek and Litvak [@bl Conjecture 4.2, p. 8 of the author preprint] proposed the inequality $\operatorname{vein}(K)\le 12$ in dimension three, with equality for the difference body $T-T$ of any tetrahedron $T$. The explicit equality family is the subject of this note.

# The six-vertex enclosure

::: theorem
For every nondegenerate tetrahedron $T$ in $\mathbb R^3$, $$\operatorname{vein}(T-T)\le 10.$$
:::

::: proof
*Proof.* The vertex index is linearly invariant. Every nondegenerate tetrahedron is an affine image of the tetrahedron with vertices $(1,1,1)$, $(1,-1,-1)$, $(-1,1,-1)$ and $(-1,-1,1)$. Translations cancel in a difference body, and uniform scaling does not change the index. It therefore suffices to study $$K=\tfrac12(T-T)=
 \operatorname{conv}\{\pm e_i\pm e_j:1\le i<j\le 3\},$$ where the signs are independent and $e_i$ are the coordinate unit vectors. The convex-hull expression follows by taking all pairwise differences of vertices. More explicitly, $$K=\{x:\ \|x\|_\infty\le 1,\ \|x\|_1\le 2\},
 \qquad
 \|x\|_K=\max\{\|x\|_\infty,\tfrac12\|x\|_1\}.$$ Indeed, within each orthant, the displayed intersection has, in absolute-value coordinates, the vertices of $[0,1]^3$ having at most two ones. A point with a fractional coordinate cannot be extreme unless the sum constraint is active, and in that case two fractional coordinates can be moved oppositely. All the zero- or one-nonzero vertices are convex combinations of the specified twelve vertices.

Let $J$ be the $3\times3$ all-ones matrix. Define $$A=2I-\frac43J,\qquad A^{-1}=\frac12I-\frac13J.$$ For $i\ne j$ we have $$\|A^{-1}(e_i-e_j)\|_1=1,\qquad
 \|A^{-1}(e_i+e_j)\|_1
 =\left|-\tfrac16\right|+\left|-\tfrac16\right|
     +\left|-\tfrac23\right|=1.$$ The same holds after reversing the overall sign. Consequently all twelve vertices of $K$ belong to $$A B_1^3=\operatorname{conv}\{\pm Ae_1,\pm Ae_2,\pm Ae_3\}.$$ Each column $Ae_i$ is a permutation of $(2/3,-4/3,-4/3)$, with gauge $\max(4/3,5/3)=5/3$. The six enclosing vertices have total gauge $6(5/3)=10$. ◻
:::

#### Terminology.

The original paper calls $T-T$ a truncated octahedron; its explicit difference-body formula instead gives the cuboctahedron. The literal regular truncated octahedron also has vertex index strictly below $12$: in the usual coordinates $L=\operatorname{conv}\{\text{permutations of }(0,\pm1,\pm2)\}$, one has $L\subseteq3B_1^3$ and $\pm2e_i\in L$. The six vertices $\pm3e_i$ of an enclosing octahedron hence have total gauge at most $9$. The main theorem follows the original explicit $T-T$ formula.

# Context and scope

The same 2007 paper posed a different conjecture (Conjecture B) for the Euclidean ball. Recent work reports a solution of that problem [@ball2026]; it does not address the tetrahedral difference equality treated here. Barritz [@barritz] reports a correction to the planar affine-regular-hexagon equality in the same 2007 paper. The present calculation is a separate three-dimensional obstruction; we found no earlier statement of it in a targeted literature search. No universal estimate $\operatorname{vein}(K)\le12$, exact value for $T-T$, or classification of actual maximizers is proved here.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot found the original conjecture, explored enclosures numerically, derived the exact rational construction, and checked the literature.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer verified the original conjecture and complete proof.
