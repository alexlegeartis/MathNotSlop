# The questions

A section is proper if its affine flat meets the interior of the host relative to its affine span. The host here is a bounded convex polytope, the convex hull of finitely many points, as in Klee’s terminology. Write $S^f(n,r)$ for the least host dimension when the required sections must include a similar copy of every $n$-polytope with $r+1$ facets. Write $S^v(n,r)$ when $r+1$ instead counts vertices, and $A^v(n,r)$ when affine equivalence replaces similarity.

> Klee singled out $S^f(2,2)$, $S^v(3,3)$, and $A^v(3,4)$: what are the least dimensions of bounded polyhedral hosts for all triangles up to similarity, all tetrahedra up to similarity, and all five-vertex three-polytopes up to affine equivalence? *Klee (1960), [Problem K22, p. 56](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60) (Klee 1960b).*

# A regular $2n$-simplex suffices

Represent the target simplex $S\subset\mathbb R^n$ by its $n+1$ facet slacks $Ax+b\ge0$. Write $e\in\mathbb R^{n+1}$ and $f\in\mathbb R^n$ for the all-ones vectors. Multiplying $A,b$ by a common positive number, arrange that $$M=A^{\mathsf T}\left(I+\frac{ee^{\mathsf T}}{n}\right)A$$ has largest eigenvalue $1$. Then $I-M$ is positive semidefinite of rank at most $n-1$. Choose a linear map $B_0:\mathbb R^n\to f^\perp\subset\mathbb R^n$ with $B_0^{\mathsf T}B_0=I-M$, and set $B=B_0-fe^{\mathsf T}A/n$. We have $$e^{\mathsf T}A+f^{\mathsf T}B=0,\qquad
 A^{\mathsf T}A+B^{\mathsf T}B=I,$$ because $f^{\mathsf T}B_0=0$ and $f^{\mathsf T}f=n$.

Take the regular $2n$-simplex of nonnegative coordinates in the affine hyperplane of $\mathbb R^{2n+1}$ with coordinate sum $1$. For sufficiently small $\varepsilon>0$, use the affine map $$x\longmapsto
 \left(\varepsilon(Ax+b),\
       \frac{1-\varepsilon e^{\mathsf T}b}{n}f+\varepsilon Bx\right).$$ Its image flat lies in that hyperplane, and lengths are multiplied by $\varepsilon$ by the two matrix identities. Compactness of $S$ gives strict positivity of all the last $n$ coordinates throughout $S$ for small enough $\varepsilon$. The first $n+1$ inequalities cut out exactly $S$, so the simplex section is the required copy. The section is proper because an interior point of $S$ maps to a point with all coordinates positive.

# No bounded host of dimension less than $2n$

Suppose $P$ is a bounded $d$-polytope with the required property. Choose a simplex $S$ in $\mathbb R^n$ positioned so no facet normal is orthogonal to the last coordinate direction $e_n$. For a sequence $\varepsilon_k\downarrow0$, take $S_k$ obtained from $S$ by multiplying the last coordinate by $\varepsilon_k$. All its unoriented facet-normal directions tend to the same line $\mathbb R e_n$, since the normal vectors transform by the inverse transpose of that diagonal map.

Choose a proper section $P\cap L_k$ similar to $S_k$. Write $E_k$ for its direction space and $u_k$ for the unit image of $e_n$ under the orthogonal part of the similarity. For each of its $n+1$ facets choose one ambient facet inequality $a_i\cdot x\le b_i$ that induces it. Such an inequality is tight at a relative interior point of the section facet. Its restriction cannot be identically tight on $L_k$ because the section is proper. At a relative interior point of the facet a nonconstant supporting inequality has exactly that facet’s supporting hyperplane. Therefore the chosen inequalities alone define the section on $L_k$.

There are finitely many ambient facet sets. Pass to a subsequence with a fixed set of $a_i,b_i$, and with $E_k\to E$ and $u_k\to u\in E$. Let $W$ be the span of the selected $a_i$. Their projections into $E_k$ are the section facet normals, so they span $E_k$ and $\dim W\ge n$. In the limit each projected normal is in $\mathbb R u$, possibly zero: the vectors are bounded and their normalized directions tend to the thin line. Consequently $$\pi_E(W)\subset\mathbb R u,\qquad
 \dim W\le(d-n)+1.$$ If $d<2n$, then $\dim W=n$. Orthogonal projection onto $W$ is an affine bijection from each $L_k$ onto $W$; its linear part has rank $n$ because its transpose $\pi_{E_k}|_W$ is onto $E_k$. The chosen inequalities depend only on this projection, so each projected section is the same full-dimensional polytope $$Q=\{y\in W:a_i\cdot y\le b_i\ \text{for all selected }i\}.$$ Yet $\pi_W(E)$ has rank at most one by transposition. Since $n\ge2$, take $y,z\in Q$ such that $y-z\notin\pi_W(E)$. Their lifts $y_k,z_k$ in each section belong to the same bounded host $P$. A subsequential limit of $y_k-z_k\in E_k$ lies in $E$ and projects to $y-z$, a contradiction.

Thus $S^f(n,n)=S^v(n,n)=2n$. In particular the least host dimensions for triangles and tetrahedra are $4$ and $6$, respectively.

# Five-vertex three-polytopes up to affine equivalence

For this separate question, the minimum is $A^v(3,4)=4$. Dimension $3$ cannot work: a full-dimensional affine section is the whole host, but the square pyramid and triangular bipyramid each have five vertices and are not even combinatorially equivalent.

There are only finitely many projective types of such polytopes. Their five homogeneous vertex columns in $\mathbb R^4$ have rank $4$ and a unique dependence up to nonzero scalar. For two configurations with matching signs in that dependence, including zeros, rescale columns by positive factors to make their dependency lines identical. An invertible linear map then sends each column of one configuration to its counterpart, and so sends the homogenized cones onto each other. In particular those configurations are projectively equivalent.

Take one homogenized cone for each type. They can all be installed as tangent cones of a single $4$-polytope. Choose distinct unit tips $v_i$. For the $i$th cone, take a linear change that sends some strictly positive cone functional to inward height $\langle-v_i,y\rangle$, and an interior vector of height one to $-v_i$. Its section at height one thus has $-v_i$ in its interior. Widen it in $v_i^\perp$ until the resulting cone $C_i$ contains all $v_j-v_i$, $j\ne i$, in its interior. This is possible because those finitely many directions have strictly positive inward height. Normalize the extreme-ray generators $g$ of each $C_i$ to height one. For each $i$, choose a small $\delta_i>0$ and include $v_i$ and the points $v_i+\delta_i g$ in the vertex stock. They lie in all the translated cones $v_j+C_j$: for $j\ne i$ this follows by selecting $\delta_i$ sufficiently small, since $v_i$ is strictly inside $v_j+C_j$. The hull $P_0$ is therefore contained in each translated cone, and contains its part of height at most $\delta_i$ by convexity. In particular it agrees locally with that cone at $v_i$ and is full-dimensional.

For any target $S$ of type $i$, a linear isomorphism from its homogenized cone to $C_i$ carries the defining height-one section to a bounded affine copy of $S$ in $C_i$. Scale that section by a small positive scalar and translate it by $v_i$. It now lies in the local cone portion contained in $P_0$, and is the whole intersection with its affine flat since $P_0\subset v_i+C_i$. It meets the interior of $P_0$ at points corresponding to the interior of $S$. No metric padding is needed for affine equivalence.

# Related Work

Klee’s broader program (Klee 1960a, 1960b) concerns all vertex and facet counts. We answer the three named values, generalizing the simplex results to all dimensions. Shephard (Shephard 1964) ruled out bounded $3$-polytopes for triangles, proving Melzak’s conjecture; Klee discussed this obstruction (Klee 1960a, 263). Bounded nonpolyhedral hosts and unbounded prisms are distinct. Naumann (Naumann 1956) constructed higher-dimensional regular-simplex sections. Here we establish the exact dimension, with a self-contained construction.

# AI Usage

OpenAI Dot developed and wrote the common-normal degeneration, regular-simplex embedding, and affine cone arguments. No computational certificate is used.

# AI Reviewers

An independent OpenAI reviewer checked the limiting facet-rank obstruction, regular-simplex construction, and projective-type and cone arguments.





Klee, Victor. 1960a. “Polyhedral Sections of Convex Bodies.” *Acta Mathematica* 103: 243–67. <https://doi.org/10.1007/BF02546358>.





———. 1960b. “Unsolved Problems in Intuitive Geometry.” <https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60>.





Naumann, Herbert. 1956. “Beliebige Konvexe Polytope Als Schnitte Und Projektionen höherdimensionaler würfel, Simplizes Und Maßpolytope.” *Mathematische Zeitschrift* 65: 91–103. <https://doi.org/10.1007/BF01473872>.





Shephard, Geoffrey C. 1964. “On a Conjecture of Melzak.” *Canadian Mathematical Bulletin* 7 (4): 561–63. <https://doi.org/10.4153/CMB-1964-052-5>.




