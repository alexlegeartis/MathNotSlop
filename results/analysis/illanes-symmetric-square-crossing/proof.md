For a finite graph $G$, let $F_2(G)$ be the Hausdorff hyperspace of its nonempty subsets of size at most two. We use its equivalent description as $\operatorname{Sym}^2(G)=(G\times G)/((u,v)\sim(v,u))$: a singleton corresponds to a repeated pair. The map forgetting multiplicity is a continuous bijection from a compact space to a Hausdorff space.

Illanes (Illanes 2013, Problem 20.2, p. 62), crediting his earlier paper (Illanes 2008), asked whether planarity of $G$ is necessary and sufficient for $F_2(G)$ to embed in $\mathbb R^4$. He singled out an example: *“Is $F_2(K_5)$ embeddable in $\mathbb R^4$?”* Planarity is sufficient (Molski 1957): for an embedding $G\subset\mathbb C$, the coefficients $(z+w,zw)$ of a monic quadratic determine its unordered pair of roots.



**Theorem 1**. *If a finite graph $G$ has a drawing on the sphere with at most one transverse crossing between edge interiors and no other identifications, then $F_2(G)$ embeds in $\mathbb R^4$. In particular $F_2(K_5)$ embeds, so planarity is not necessary.*





*Proof.* It remains to consider a drawing with one crossing $c$. The argument has two steps.

*Lift the crossing onto two sheets.* Take a small disk at $c$ in which the image consists of a horizontal and a vertical strand. Place two disjoint short vertical slits across the horizontal strand, one on either side of $c$, missing the vertical strand. Their four endpoints lie off the drawing. Cut two copies of the sphere along these slits and glue the opposite banks crosswise. This gives a connected double cover branched at precisely the four endpoints. Draw the graph in the first sheet except for the horizontal segment between the slits, which goes in the second sheet. Its ends join to the first sheet across the glued banks, and the strands at $c$ now pass through different points. The resulting lift of $G$ is an embedding. Its image $A$ avoids the branch points and meets both points of exactly one projection fiber: the fiber over $c$.

Identify the sphere with the Riemann sphere and change coordinates so that the branch values are $0,1,\lambda,\infty$. The smooth projective completion $E$ of $$y^2=x(x-1)(x-\lambda)$$ has the same branched double cover, by projection onto $x$. Indeed, off the four branch values both covers have the unique double-cover monodromy interchanging sheets along each meridian, and their equivalence extends over the branch points by the disk model $z\mapsto z^2$. The surface $E$ is an oriented torus: its Euler characteristic is $2\cdot 2-4=0$. Let $O$ be its sole point at infinity. All points of $A$ are affine and unramified for $x$.

*Record a secant by its third point and slope.* Given $k=\{u,v\}\in\operatorname{Sym}^2(A)$, take the line through $u,v$, using the tangent when $u=v$. There is exactly one vertical line arising this way: it joins the two lifts of $c$. No tangent at a point of $A$ is vertical. For every other pair let $m$ be the slope of its line and $r\in E$ the third intersection with the cubic, counting multiplicity. For the unique vertical pair put $r=O$.

In the nonvertical case the line has equation $y=mx+b$; the abscissae of its three intersections are the roots, with multiplicity, of $x(x-1)(x-\lambda)-(mx+b)^2$. Hence $$x(r)=1+\lambda+m^2-x(u)-x(v),\qquad y(r)=mx(r)+b .$$ This proves continuity of $r$ wherever $m$ is finite, including at a repeated pair: there $y$ is a holomorphic function of the local coordinate $x$, so its divided differences extend with value $dy/dx$. As a pair approaches the vertical pair, its two abscissae coalesce but its ordinates have distinct limits. Thus $|m|\to\infty$ and $|x(r)|\to\infty$, so $r\to O$.

Use this formula also to normalize the slope. Define $$k\longmapsto
\begin{cases}
  \bigl(r,\ m/(1+|x(r)|)\bigr),&r\ne O,\\[2pt]
  (O,0),&r=O .
\end{cases}$$ At the vertical pair $|x(r)|/|m|^2\to1$ by the displayed formula, so the second coordinate tends to zero. For $r\ne O$, multiplying it by $1+|x(r)|$ recovers $m$. The line is then determined by $r$ and its slope $m$; removing one copy of $r$ from its three intersections with the cubic recovers $k$, even for a tangent or a flex. The exceptional value has a single preimage by construction. We have therefore embedded the compact space $\operatorname{Sym}^2(A)$ in $E\times\mathbb C$. As a real manifold this product is $(S^1)^2\times\mathbb R^2\cong(\mathbb C\setminus\{0\})^2$, an open subset of $\mathbb R^4$. ◻



#### Examples and scope.

Draw the triangular bipyramid on the sphere with poles $N,S$. Its graph is $K_5$ minus the edge $NS$; add this edge through the interiors of two faces sharing an equatorial edge, crossing that edge once. For $K_{3,3}$ take a six-cycle with three opposite chords; put two chords inside the cycle and the third outside. The theorem applies to both drawings. By Castañeda’s three-dimensional characterization (Castañeda 2002), four is the least embedding dimension for the symmetric square of either graph.

The classification of *all* finite graphs with this property, Problem 20.1 of (Illanes 2013), is not established here. For example, take two disjoint copies of $K_5$ and join them by an edge. Choosing one point in each copy exhibits $K_5\times K_5$ inside the symmetric square of the joined graph. This product does not embed in $\mathbb R^4$ (Skopenkov 2003).

#### AI Usage.

OpenAI Dot developed the four-point branched-cover construction and the cubic secant coordinates. Preliminary combinatorial tests did not establish the theorem and are not used in its proof.

#### AI Reviewers.

An independent OpenAI Dot reviewer checked the sheet gluing, the uniqueness of the vertical pair, the recovery of repeated intersections, continuity at that pair, and the distinction between Problems 20.1 and 20.2. No human review or machine-checked proof is claimed.





Castañeda, Enrique. 2002. “Embedding Symmetric Products in Euclidean Spaces.” In *Continuum Theory (Denton, TX, 1999)*, 230:67–79. Lecture Notes in Pure and Applied Mathematics. New York: Marcel Dekker.





Illanes, Alejandro. 2008. “A Nonlocally Connected Continuum Whose Second Symmetric Product Can Be Embedded in $\mathbb R^3$.” *Questions and Answers in General Topology* 26: 115–19.





———. 2013. “Models of Hyperspaces.” *Topology Proceedings* 41: 39–64. <https://topology.nipissingu.ca/tp/reprints/v41/tp41004s.pdf>.





Molski, R. 1957. “On Symmetric Products.” *Fundamenta Mathematicae* 44: 165–70. <https://doi.org/10.4064/fm-44-2-165-170>.





Skopenkov, Mikhail. 2003. “Embedding Products of Graphs into Euclidean Spaces.” *Fundamenta Mathematicae* 179 (3): 191–98. <https://doi.org/10.4064/fm179-3-1>.




