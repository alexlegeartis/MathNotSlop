# Original question

Ziegler records Kalai’s question, “Does every polytope have a perfect shelling?” (Ziegler 1995, Exercise 8.9(v), p. 237). A shelling is *perfect* when, for each facet $F$, the order of its ridges induced by the ambient order of the other facets meeting $F$ along a ridge is itself a shelling of $\partial F$. Pineda Villavicencio repeats the question and asks it separately for simple polytopes (Villavicencio 2024, Exercise 2.15.20(i)–(ii)). Both questions have a negative answer.



**Theorem 1**. *If the polar of a neighborly simplicial $4$-polytope $Q$ admits a perfect shelling, then $Q$ has a universal edge. In particular, the simple $4$-polytope dual to the ten-vertex neighborly polytope $M^{10}_{416}$ has no perfect shelling.*





*Proof.* After translating an interior point of $Q$ to the origin, put $P=Q^\circ$ and denote by $F_a$ the facet of $P$ dual to a vertex $a$ of $Q$. Suppose a perfect shelling of $P$ starts with $F_a,F_b$. For any other vertex $w$, both $aw$ and $bw$ are edges of $Q$ by neighborliness. Thus $F_a\cap F_w$ and $F_b\cap F_w$ are distinct polygon facets of the $3$-polytope $F_w$, and they are the first two facets in the induced shelling of $\partial F_w$.

The first two facets of such a shelling must meet along an edge. In particular $F_a\cap F_b\cap F_w$ is an edge of $P$. By polarity its dual is a $2$-face of $Q$ containing $a,b,w$, and this face is the triangle $abw$ because $Q$ is simplicial. As this holds for every $w\ne a,b$, the edge $ab$ is universal: its edge figure contains a vertex for every vertex of $Q$ other than $a,b$.

The neighborly $4$-polytope $M^{10}_{416}$ has no universal edge (Richter and Sturmfels 1991, 404). Its polar is simple and therefore disproves even the simple-polytope version. ◻



# Related Work

The ten-vertex witness comes from Altshuler’s classification (Altshuler 1977); its realization is due to Bokowski and Sturmfels (Bokowski and Sturmfels 1987). Richter and Sturmfels explicitly identify it as a neighborly $4$-polytope without universal edges. We use that classical witness and the first two steps of the induced facet shellings. We make no claim about the separate question for cubical polytopes.

# AI Usage

An OpenAI research agent found the first-two-facets obstruction and matched it to the classical universal-edge-free witness.

# AI Reviewers

A separate OpenAI research agent checked the induced ridge order, the polarity argument and the historical witness, and independently screened related literature.





Altshuler, Amos. 1977. “Neighborly 4-Polytopes and Neighborly Combinatorial 3-Manifolds with Ten Vertices.” *Canadian Journal of Mathematics* 29: 400–420. <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4A1D2AEF6D1A2AD3E914F9E68F3DDF5A/S0008414X0002472Xa.pdf#page=20>.





Bokowski, Jürgen, and Bernd Sturmfels. 1987. “Polytopal and Nonpolytopal Spheres: An Algorithmic Approach.” *Israel Journal of Mathematics* 57: 257–71. <https://doi.org/10.1007/BF02766213>.





Richter, Jürgen, and Bernd Sturmfels. 1991. “On the Topology and Geometric Construction of Oriented Matroids and Convex Polytopes.” *Transactions of the American Mathematical Society* 325: 389–412. [https://citeseerx.ist.psu.edu/document?doi=23dc28caef3c6946cb6d3cfd7c66aac2065d3c99\\repid=rep1\\type=pdf#page=16](https://citeseerx.ist.psu.edu/document?doi=23dc28caef3c6946cb6d3cfd7c66aac2065d3c99\&repid=rep1\&type=pdf#page=16).





Villavicencio, Guillermo Pineda. 2024. *Polytopes and Graphs*. Vol. 211. Cambridge Studies in Advanced Mathematics. Cambridge University Press. <https://www.cambridge.org/core/books/polytopes-and-graphs/DE65BC0E3A800C8B10DDEF02935C25D8>.





Ziegler, Günter M. 1995. *Lectures on Polytopes*. Vol. 152. Graduate Texts in Mathematics. Springer. <https://doi.org/10.1007/978-1-4613-8431-1>.




