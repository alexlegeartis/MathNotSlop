#### Original question.

For a locally finite thin poset the order probability of a pair is the limit under uniform random linear extensions of finite convex sets in an increasing exhaustion (Brightwell 1988). Here thin means that the number of incomparable elements is uniformly bounded. Brightwell’s Conjecture 10 (Brightwell 1989, 379–80) asserts that posets with no pair whose order probability lies in $[1/3,2/3]$ are linear sums of $L_2,L_{32},L_{33}$ and singletons. The three ladders are semiorders. This conjecture is distinct from the finite $1/3$–$2/3$ conjecture.



**Theorem 1**. *Order $\mathbb Z$ by $i<_{P}j$ for $j-i\ge2$, except that $i$ and $i+3$ are incomparable when $i\equiv0,1\pmod5$. This is an irreducible width-two counterexample to Brightwell’s Conjecture 10, and every element has at most three incomparable neighbors. No counterexample has at most two incomparable neighbors at every element.*





*Proof.* Two positive comparable gaps sum to at least four, which proves transitivity. The even and odd classes are chains, and the exceptional pairs $(5k,5k+3)$ and $(5k+1,5k+4)$, over all $k$, are disjoint, so each point has at most three incomparable neighbors. Adjacent integer pairs are incomparable, so the poset is irreducible as a linear sum. The integers $0,1,2,3$ induce $2+2$, with just the comparabilities $0<_{P}2$ and $1<_{P}3$. Thus the poset is not a semiorder and is not one of Brightwell’s three irreducible examples.

#### Tiling the extensions.

Read an extension of a finite induced subset from its beginning. At a stage where the smallest remaining index is $i$, only $i+1$ and the permitted $i+3$ can be placed before $i$. If both are present and $i+3$ comes first relative to $i$, then $i+1$ must precede $i+3$. After $i+3$ and $i$ have been placed, $i+2$, if present, must be next: its only larger incomparable index is the already placed $i+3$. Thus the extension is uniquely an increasing sequence of blocks: a singleton, an adjacent swap, or a block at $i\equiv0,1\pmod5$ occupying the present indices in $[i,i+3]$ in the relative order $i+1,i+3,i,i+2$. The latter block must contain $i$ and $i+3$. Conversely, all these blocks are legal and concatenation in increasing block order respects every comparability. In a consecutive region their lengths are $1,2,4$.

#### Transfer at the two ends.

Let $A_j$ and $B_j$ count the extensions of the indices respectively below $j$ and at or above $j$ in the finite induced subset. In a filled consecutive region, $$B_i=B_{i+1}+B_{i+2}+\mathbf1_{i\equiv0,1\ (5)}B_{i+4}.$$ Given $C=B_{5(k+1)}$ and $D=B_{5(k+1)+1}$, the five preceding suffix counts $B_{5k+r}$ for $r=4,3,2,1,0$ are $$C+D,\quad 2C+D,\quad 3C+2D,\quad 6C+3D,\quad 10C+6D.$$ The period matrix for phases 0 and 1 is thus $\bigl(\begin{smallmatrix}10&6\\6&3\end{smallmatrix}\bigr)$. Its Perron root is $\lambda=(13+\sqrt{193})/2$, and its positive eigenvector normalized to first entry 1 is $(1,x)$, with $6x^2+7x-6=0$ and $0<x<1$. The other eigenvalue has strictly smaller modulus. Relative convergence of matrix powers is uniform over nonzero nonnegative boundary vectors: the positive left Perron vector bounds the leading coefficient below by a positive constant times the boundary vector’s $1$-norm. Each fixed central interval fills eventually in any exhaustion, so $B_j/B_0\to b_j$ with $$(b_0,b_1,b_2,b_3,b_4)
 =\left(1,x,\frac{3+2x}{\lambda},\frac{2+x}{\lambda},\frac{1+x}{\lambda}\right),
 \qquad b_{j+5}=b_j/\lambda .$$ Reflection $i\mapsto4-i$ takes allowed four-block starts to $1-i$, preserving the admissible block partitions even with missing integer sites. It takes the count below $j$ to a suffix count at $5-j$ in the reflected set. Thus $A_j/A_0\to a_j=b_{5-j}/b_5$, with the same boundary independence.

#### Marked blocks.

For a specified block of length $\ell$ at $i$ in the filled region, the count is $A_iB_{i+\ell}$. Partitioning extensions by the block that covers 0 gives the limiting total count normalized by $A_0B_0$: $$K=x+x^2+b_2+b_4,\qquad \lambda K=10+12x+3x^2 .$$ These contributions come from the singleton at 0, swaps starting at $-1,0$, and the four-block starting at 0. An adjacent reversal at $j$ occurs for the swap at $j$ or for a four-block starting at $j$ or $j-2$. The normalized swap weights in phases $0,\ldots,4$ are $b_2,(1+x)b_3,(1+x)b_3,b_2,x^2$; both possible four-block weights are $b_4$. Thus the adjacent reversal probabilities have common denominator $\lambda K$ and numerators $$4+3x,\quad (1+x)(3+x),\quad (1+x)(3+x),\quad 4+3x,\quad 6x+3x^2 .$$ The denominator minus three times these numerators is respectively $1-x/2,1,1,1-x/2,4+x$. A gap-three reversal at an allowed phase has still smaller numerator $1+x$, and all other reversals are impossible. Thus every pair has order probability outside $[1/3,2/3]$.

#### Optimality of three.

The incomparability components of any poset are its linear-sum components: an outside vertex lies on the same side of both endpoints of any incomparable edge in a component, and the same comparison therefore holds across a whole pair of components. The order probabilities within a component are unchanged by this sum, by concatenation of extensions in each finite convex restriction. If every point has at most two incomparable neighbors, each component is a singleton, finite path or cycle, ray, or double ray. A finite nonsingleton component has width at most two, except the three-element antichain. The antichain has a balanced pair of probability $1/2$, and Linial’s theorem gives a balanced pair for finite width two (Linial 1984); see also (Brightwell 1989, Thm. 4).

In a ray or double ray label consecutive graph vertices by consecutive integers. On each four consecutive vertices the comparabilities are exactly the pairs with offsets $02,03,13$. Transitivity forces their orientations to be all forward in the index order or all backward: a directed two-edge path would join an incomparable pair. Overlapping four-windows share a gap-two edge, so the orientation is consistent along the entire path. This determines all greater gaps by transitivity. On a ray the first adjacent pair has limiting reversal probability $\varphi^{-2}=(3-\sqrt5)/2\in(1/3,2/3)$, since reversal at the boundary uses the first dimer in a monomer/dimer tiling, of relative count $F_{m-1}/F_{m+1}$ on $m$ vertices. The double ray is exactly $L_2$, up to reversal of the integer indices. Hence a poset with maximum incomparability degree two satisfying the condition is a linear sum only of singletons and copies of $L_2$. ◻



#### Scope.

The exhaustion convention and the three original examples are due to Brightwell. Later balance bounds for all thin posets and the 2026 improvement for finite posets (Brightwell, Felsner, and Trotter 1995; Aires et al. 2026) address different extremal questions. The counterexample does not bear on the finite conjecture, the possible width threshold, or Brightwell’s separate Conjecture 11.

# AI Usage

OpenAI Dot screened periodic incomparability patterns, derived the unique block decomposition and positive transfer, and checked the exact limiting probabilities. The proof does not depend on the screening computation.

# AI Reviewers

A separate OpenAI Dot review checked the exact conjecture, both periodic block constructions, uniform convergence over convex exhaustions, the exact ratios, and minimality of three incomparable neighbors.





Aires, Max, Swee Hong Chan, Igor Pak, and Greta Panova. 2026. “Breaking the Infinite Barrier in the $1/3$–$2/3$ Conjecture.” arXiv:2609.30888. <https://arxiv.org/abs/2609.30888>.





Brightwell, Graham R. 1988. “Linear Extensions of Infinite Posets.” *Discrete Mathematics* 70 (2): 113–36. <https://doi.org/10.1016/0012-365X(88)90087-8>.





———. 1989. “Semiorders and the $1/3$–$2/3$ Conjecture.” *Order* 5: 369–80. <https://doi.org/10.1007/BF00353656>.





Brightwell, Graham R., Stefan Felsner, and William T. Trotter. 1995. “Balancing Pairs and the Cross Product Conjecture.” *Order* 12: 327–49. <https://trotter.math.gatech.edu/papers/97.pdf>.





Linial, Nathan. 1984. “The Information-Theoretic Bound Is Good for Merging.” *SIAM Journal on Computing* 13 (4): 795–801. <https://doi.org/10.1137/0213049>.




