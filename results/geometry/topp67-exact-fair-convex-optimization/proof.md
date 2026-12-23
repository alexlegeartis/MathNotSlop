# The optimization question

In TOPP Problem 67, Nandakumar and Ramana Rao ask both whether fair convex partitions exist and how to find one minimizing the total length of the cuts, or equivalently the sum of the piece perimeters (Nandakumar and Ramana Rao 2007). We address the latter question within fair convex partitions. Akopyan, Avvakumov and Karasev already give existence for every prescribed number of pieces (Akopyan, Avvakumov, and Karasev 2026, Theorem 1.1). Armaselu and Daescu give efficient constructions for two pieces and for powers of two (Armaselu and Daescu 2014); Campillo, Gonzalez-Lima and Uribe give a numerical method for finding fair partitions (Campillo, Gonzalez-Lima, and Uribe 2024). Here the output is a global length minimizer, not just a fair partition or an approximate minimizer.



**Theorem 1**. *Let $P$ be a convex $m$-gon with real algebraic vertices and nonempty interior, and let $n\ge1$. There is an exact algorithm returning the minimum cut length and a minimizing fair convex partition of $P$ into $n$ pieces. It reduces the question to $(m+n)^{O(n)}$ combinatorial patterns with $O(n)$ variables and constraints of degree at most two per pattern.*



For arbitrary real vertices the geometric reduction is the same; an effective computation then requires exact arithmetic, sign and root operations on the input coefficients. We make no claim of practical or bit complexity.

# A small planar skeleton

Every convex piece is a polygon. Indeed, fix a piece $C$ and for each other piece choose a line weakly separating the two with $C$ in its assigned closed halfplane. Then $C$ is the intersection of these halfplanes with $P$. If a point in the intersection lay outside $C$, moving it slightly toward a point of $\operatorname{int}C$ would make every inequality strict while keeping it outside $C$. It would then belong to none of the other pieces, a contradiction.

Form the straight planar graph of the piece boundaries, including the $m$ input vertices. Suppress every degree-two collinear vertex other than an input vertex. An interior vertex cannot have degree one or two nonopposite incident rays: some adjacent piece would occupy a sector of angle larger than $\pi$. An added vertex on the outer boundary, unless suppressed, has an internal incident edge. Thus, writing $V,E,c$ for the numbers of vertices, edges and components, we have $2E\ge3V-m$. The faces are the $n$ piece interiors and the exterior, so Euler’s formula gives $E=V+n-c$. Hence $$V-m\le2n-2,\qquad
 E_{\mathrm{int}}=(V-b)+n-c\le3n-3,$$ where $b\ge m$ counts the boundary vertices. The argument does not require the internal edges to form a connected graph.

# Finite patterns and exact constraints

For $n=1$ the optimum is zero. Otherwise enumerate up to $2n-2$ new vertices: each lies either in the interior or on a selected side of $P$, in a specified order along that side. Choose up to $3n-3$ internal edges by their endpoints. Contract each outer-boundary chain between consecutive internal-edge endpoints to a directed boundary arc, whose expansion through the known corners is stored. If there are no such endpoints, designate one fixed vertex as the start of the outer boundary loop. There are only $O(n)$ arcs and internal edges.

Use each boundary arc once counterclockwise and each internal edge once in each direction. Enumerate their decompositions into $n$ cyclic lists with matching endpoints. Reject repeats of a vertex within an expanded cycle. The choices of positions along the input boundary and the edge endpoint labels give $(m+n)^{O(n)}$ possibilities, as do the permutations and breaks of the $O(n)$ directed arcs and edges. Every genuine partition gives one of these patterns.

The coordinates of the new vertices are variables. Impose their location and ordering constraints and pairwise distinctness. One may require that the internal segments meet only at shared endpoints, and that their interiors lie in $\operatorname{int}P$. These are degree-at-most-two sign conditions by the usual determinant and interval tests for segment intersection. For each expanded cycle $v_1,\ldots,v_r$, require $$\det(v_{i+1}-v_i,v_k-v_i)\ge0\quad\text{for all }i,k,
 \qquad
 \frac12\sum_i\det(v_i,v_{i+1})=\frac{|P|}{n}.$$ Indices are cyclic. These conditions make the cycle the counterclockwise boundary of its convex hull. Every edge is on a supporting line and runs forward along the hull boundary; the hull is two-dimensional by the positive shoelace value. A second circuit would revisit an extreme corner, excluded by the distinct vertex list. Thus the cycle bounds a convex piece.

Coverage and non-overlap now follow from cancellation. Away from the cycle boundaries, sum their winding numbers. Each internal edge contributes opposite directions and cancels, leaving the winding number of the positively oriented boundary of $P$. Since each cycle bounds a convex piece, the sum is exactly the number of piece interiors containing the point. It is one inside $P$ and zero outside. Closedness gives full coverage.

For each internal edge $ab$ introduce $\ell_{ab}\ge0$ with $\ell_{ab}^2=\|a-b\|^2$. The length of a boundary arc is the sum of known complete side lengths and linear endpoint terms along its two end sides. Thus the perimeters in a fixed pattern are linear expressions in the length and position variables. Set them equal. Total cut length is $\sum_{ab}\ell_{ab}$, and the sum of the piece perimeters is $\operatorname{perim}(P)+2\sum_{ab}\ell_{ab}$. No further variables are needed. All of these constraints are degree at most two over the field of the input coordinates and boundary lengths.

# Finding the attainable minimum

A minimizing sequence of labeled fair partitions has a simultaneously Hausdorff-convergent subsequence of pieces by Blaschke selection. Areas and perimeters are continuous, the latter by the Cauchy width formula. The limiting pieces have disjoint interiors: a disk strictly inside two limiting pieces would force a smaller common disk in both approximating pieces by support-function convergence. Equality of total area and closedness give coverage. Thus the limit is a fair partition attaining the infimum.

For each pattern, use one free scalar $s$ and existentially quantify the remaining variables to ask whether a fair partition has cut length at most $s$. Quantifier elimination gives an exact one-variable semialgebraic set for the possible thresholds (Basu, Pollack, and Roy 1996). Take the lowest threshold over the finitely many patterns. It belongs to some feasible pattern by attainment; exact semialgebraic sampling there recovers a minimizing partition. The algorithm works for fixed algebraic input even when the minimizer cannot be described by a chosen heuristic family of partitions. It does not concern unconstrained nonconvex cuts.

# AI Usage

OpenAI Dot developed the sparse planar encoding, winding-number coverage test, and exact optimization reduction, and checked the primary question and related algorithms.

# AI Reviewers

An independent OpenAI reviewer checked the skeleton bounds, the geometric constraints and winding argument, and attainment of the optimum.





Akopyan, Arseniy, Sergey Avvakumov, and Roman Karasev. 2026. “Convex Fair Partitions into an Arbitrary Number of Pieces.” *Advances in Mathematics* 493: 110927. <https://doi.org/10.1016/j.aim.2026.110927>.





Armaselu, Bogdan, and Ovidiu Daescu. 2014. “Algorithms for Fair Partitioning of Convex Polygons.” In *Combinatorial Optimization and Applications*, 8881:53–65. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-319-12691-3_5>.





Basu, Saugata, Richard Pollack, and Marie-Françoise Roy. 1996. “On the Combinatorial and Algebraic Complexity of Quantifier Elimination.” *Journal of the ACM* 43 (6): 1002–45. <https://doi.org/10.1145/235809.235813>.





Campillo, Mathilda, Maria D. Gonzalez-Lima, and Bernardo Uribe. 2024. “A General Algorithm for Convex Fair Partitions of Convex Polygons.” *Fixed Point Theory and Algorithms for Sciences and Engineering* 2024: 13. <https://doi.org/10.1186/s13663-024-00769-y>.





Nandakumar, R., and N. Ramana Rao. 2007. “Fair Partitioning of Convex Polygons.” The Open Problems Project, Problem 67. <https://topp.openproblem.net/p67>.




