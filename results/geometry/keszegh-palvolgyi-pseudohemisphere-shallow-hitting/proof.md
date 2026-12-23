# The conjecture

Let $S$ be a finite set on a sphere. The traces of a hemisphere family are its intersections with $S$; they are containment-free if none contains another. A $c$-shallow hitting set is a subset of $S$ that meets each trace in at least one and at most $c$ points.

In the March 2015 revision of their paper, Keszegh and Pálvölgyi conjectured $c=2$ for containment-free pseudohemispheres (Keszegh and Pálvölgyi 2015, 11). They restated the conjecture in the final version (Keszegh and Pálvölgyi 2019, Definition 1.5 and Section 4, preprint p. 17); Keszegh also lists it as open in his 2024 dissertation (Keszegh 2024, 54). Theorem 4.6 in the final version provides a $4$-shallow bound in their abstract trace model. An arrangement of ordinary hemispheres is an admissible special case: each boundary is a great circle, and each pair of distinct boundaries crosses twice.



**Theorem 1**. *There is a containment-free family of traces of ten ordinary hemispheres on eight points in $S^2$ with no $2$-shallow hitting set. It has a $3$-shallow hitting set.*



# The example

The points are the positive normalizations to $S^2$ of the row vectors below, in order from $1$ to $8$. $$\begin{pmatrix}
 2&-3&2\\1&1&-4\\3&-2&-1\\-3&1&2\\
 0&2&5\\-1&-1&-2\\-3&-1&0\\4&1&-2
 \end{pmatrix}.$$ In the next table, an ordinary open hemisphere consists of the points having positive dot product with its normal. The last column lists the eight dot products in order, before normalization. $$\begin{array}{c|c|c}
 & \text{normal} & \text{trace} \\ \hline
A & (-4,11,-3) & 24578\\
B & (7,8,4) & 358\\
C & (0,-7,3) & 13567\\
D & (0,1,2) & 145\\
E & (-4,13,-5) & 24568\\
F & (6,7,5) & 158\\
G & (2,-7,0) & 13678\\
H & (-2,-1,-3) & 267\\
I & (-2,-1,0) & 467\\
J & (10,-5,1) & 1238
\end{array}$$ $$\begin{array}{c|rrrrrrrr}
 & 1&2&3&4&5&6&7&8 \\ \hline
A & -47 & 19 & -31 & 17 & 7 & -1 & 1 & 1\\
B & -2 & -1 & 1 & -5 & 36 & -23 & -29 & 28\\
C & 27 & -19 & 11 & -1 & 1 & 1 & 7 & -13\\
D & 1 & -7 & -4 & 5 & 12 & -5 & -1 & -3\\
E & -57 & 29 & -33 & 15 & 1 & 1 & -1 & 7\\
F & 1 & -7 & -1 & -1 & 39 & -23 & -25 & 21\\
G & 25 & -5 & 20 & -13 & -14 & 5 & 1 & 1\\
H & -7 & 9 & -1 & -1 & -17 & 9 & 7 & -3\\
I & -1 & -3 & -4 & 5 & -2 & 3 & 7 & -9\\
J & 37 & 1 & 39 & -33 & -5 & -7 & -25 & 33
\end{array}$$ No dot product vanishes. The normals are pairwise nonproportional. The five triples $B,D,F,H,I$ are in none of the larger traces, and $J$ is in none of the four traces of size five. Thus the traces are containment-free.

Suppose that $T$ meets every trace in one or two points.

1.  If $8\in T$, hitting $D$ requires $1,4$, or $5$ to belong to $T$. If $1\in T$, the two points $1,8$ in $G$ prohibit $6,7$, and their presence in $J$ prohibits $2$. If instead $4$ or $5$ belongs to $T$, that point together with $8$ in $A$ and $E$ prohibits $2,6,7$. Either way $T$ misses $H$.

2.  If $8,5\notin T$, hitting $F$ and $B$ forces $1,3\in T$. Then $C$ prohibits $6,7$, and hitting $H$ forces $2$. This gives three points of $J$.

3.  If $8\notin T$ but $5\in T$, membership of $2$ would make $A,E$ prohibit $4,6,7$, missing $I$. Thus $2\notin T$. Hitting $H$ now forces $6$ or $7$. That point together with $5$ in $C$ prohibits $1,3$, so $T$ misses $J$.

All possibilities give a contradiction. On the other hand, $\{1,2,3,4\}$ has intersection counts $(2,1,2,2,2,1,2,1,1,3)$, in the order $A,\ldots,J$.

The example does not address whether all containment-free pseudohemisphere hypergraphs admit a $3$-shallow hitting set. Neither does it refute the separate polychromatic bound discussed as a consequence of the conjecture.

# AI Usage

OpenAI Dot searched finite signed incidence patterns, reduced the example, found an ordinary hemisphere realization, checked its integer signs, and developed the three-case contradiction. The table and case proof are sufficient to check the result without code.

# AI Reviewers

Two independent OpenAI reviews recomputed the integer signs and checked all $256$ subsets and the containment-free hypothesis. They also checked the case proof, the admissibility of ordinary hemispheres, and the original conjecture and its dissertation restatement. No Lean formalization is claimed.





Keszegh, Balázs. 2024. “Geometric Hypergraphs and Tangency Graphs.” Doctoral dissertation submitted to the {Hungarian Academy of Sciences}, Budapest: Hungarian Academy of Sciences. <https://www.renyi.hu/~keszegh/papers/nagydoktori09.1.pdf#page=57>.





Keszegh, Balázs, and Dömötör Pálvölgyi. 2015. “An Abstract Approach to Polychromatic Coloring: Shallow Hitting Sets in ABA-Free Hypergraphs and Pseudohalfplanes.” <https://arxiv.org/pdf/1410.0258v2#page=11>.





———. 2019. “An Abstract Approach to Polychromatic Coloring: Shallow Hitting Sets in ABA-Free Hypergraphs and Pseudohalfplanes.” *Journal of Computational Geometry* 10 (1): 1–26. <https://jocg.org/index.php/jocg/article/view/3067>.




