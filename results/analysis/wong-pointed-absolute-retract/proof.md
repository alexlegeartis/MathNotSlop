# Question

Problem O.1 in the 1977 problem section (“Problem Section” 1977, 664), reprinted in (Pearl 2003, 39), asks: *In particular, is every point pointed in a compact AR?* Being pointed at $p$ means admitting a strong deformation $H$ onto $p$ such that $H_t^{-1}(\{p\})=\{p\}$ for all $t<1$. We answer this last yes/no question, not the preceding open-ended question about sufficient conditions.

# Counterexample

Attach disks to a wedge of circles $x,y$, along the piecewise-linear loops $x^2y^{-3}$ and $xy^{-1}$, to obtain $M$. Write $Y$ for the complex with just the first disk and $p$ for the tip of the second disk, viewed as a cone on its attaching circle. Mapping cones of piecewise-linear maps are finite polyhedra, so $M$ is a compact metrizable ANR.

The two relations first give $x=y$, then $x=1$, so $M$ is simply connected. The Euler characteristic is one. The second homology is free abelian as a subgroup of the cellular two-chains and has rank zero. All other reduced homology vanishes by simple connectivity and dimension. Hurewicz and Whitehead give contractibility. A contractible metrizable ANR is an AR.

The punctured second disk retracts along radii onto its attaching loop, so $M\setminus\{p\}$ deformation retracts onto $Y$. An open tip neighborhood $U$ of radius less than $1/2$ has $U\setminus\{p\}\cong S^1\times(0,1/2)$. Its generator maps under radial retraction to $xy^{-1}$.

If a pointed deformation existed, continuity and compactness of the loop $y$ would give a time $t<1$ when the deformation sends the entire loop into $U$. Because the deformation does not meet $p$ on this loop at any time up to $t$, it would give a free homotopy in $M\setminus\{p\}$ from $y$ to a loop in $U\setminus\{p\}$. In $\pi_1(Y)$, this would make $y$ conjugate to a power of $xy^{-1}$. But the homomorphism $$\langle x,y\mid x^2=y^3\rangle\longrightarrow S_3,\qquad
  x\longmapsto(12),\qquad y\longmapsto(123)$$ sends $y$ to an element of order three and $xy^{-1}$ to a transposition. No power of a transposition has order three, a contradiction.

#### Related work.

Wong’s statement records a sufficient condition involving an Eilenberg–Mac Lane homotopy type for the punctured space. The counterexample uses the relationship between the fundamental groups of the local punctured neighborhood and of the global punctured space.

# AI Usage

OpenAI Dot devised the punctured-neighborhood obstruction, found the two-relator presentation and its $S_3$ test, checked the original formulation, and drafted the note.

# AI Reviewers

A separate OpenAI Dot research agent checked the 1977 statement, triangulability and contractibility, the cone-tip collar, and the free-homotopy obstruction.





Pearl, Elliott, ed. 2003. *Problems from Topology Proceedings*. Topology Atlas.





“Problem Section.” 1977. *Topology Proceedings* 2: 658–88. <https://topology.nipissingu.ca/tp/reprints/v02/tp02219.pdf#page=8>.




