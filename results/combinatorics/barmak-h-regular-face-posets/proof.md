# Original question

Let $h(x)$ be the maximum number of strict inequalities in a chain ending at $x$. Barmak observes that in the face poset of a finite $h$-regular CW complex each strict lower interval $P_{<x}$ is a finite model of $S^{h(x)-1}$. He then writes:

> “However it is unknown whether this is a sufficient condition for being the face poset of an h-regular complex” *[Barmak, p. 98](https://www.maths.ed.ac.uk/~v1ranick/papers/barmak2.pdf#page=117) (Barmak 2011)*

A CW complex is $h$-regular when closed cells are subcomplexes and each attaching map is a homotopy equivalence onto its image (Barmak 2011, Definition 7.1.2). For a finite poset, the finite-model condition here is equivalently that its order complex have the specified homotopy type.



**Theorem 1**. *If $P$ is a finite poset and the order complex of $P_{<x}$ is homotopy equivalent to $S^{h(x)-1}$ for each $x\in P$, then $P$ is the face poset of a finite $h$-regular CW complex. The cell of $x$ has dimension $h(x)$. Here $S^{-1}$ denotes the empty complex.*





*Proof.* Create one cell for each element of $P$, in order of increasing height. Inductively require that the closure of a cell labelled $y$ consist precisely of the cells with labels at most $y$. When adding the cell of $x$, the cells with labels strictly below $x$ form a subcomplex $A_x$. It is finite and $h$-regular and its face poset is $P_{<x}$. By Barmak’s finite-model theorem (Barmak 2011, Theorem 7.1.7) and McCord’s order-complex map, $A_x$ and the realization of the order complex of $P_{<x}$ have the same weak homotopy type. Since both are CW complexes, Whitehead’s theorem gives the same homotopy type.

Write $d=h(x)$. For $d=0$ add an isolated point. For $d=1$, the subcomplex $A_x$ is a discrete space homotopy equivalent to $S^0$, hence has exactly two points; attach an interval with those endpoints. For $d\geq2$, fix a homotopy equivalence $f:S^{d-1}\to A_x$. We need an attaching map that is onto $A_x$, not merely one with image lying in $A_x$. The connected finite CW complex $A_x$ is compact, metrizable and locally connected, so the Hahn–Mazurkiewicz theorem gives a surjection from $[0,1]$ onto $A_x$. Prepend a path so that this surjection starts at the value of $f$ at the basepoint. Composing with a surjection $S^{d-1}\to[0,1]$ sending the basepoint to $0$ gives a based null-homotopic surjection $g:S^{d-1}\to A_x$.

Pinch $S^{d-1}$ onto a wedge of two spheres and apply $f$ to one summand and $g$ to the other. The resulting map is surjective and homotopic to $f$: contract the second summand’s map relative to the basepoint and use that the pinch followed by projection to the first sphere has degree $+1$. Attach the $d$-cell by this surjective homotopy equivalence. Its boundary is exactly $A_x$, so the new closure and incidence satisfy the induction requirements. ◻



# Related Work

Kukieła (Kukieła 2013, Lemma 16) attaches cells for maximal elements to an order-complex base to obtain a homotopy-equivalent CW complex. The question here asks for the prescribed face poset itself. Making the attaching maps onto the entire lower subcomplex and carrying out the construction at every height ensures that stronger incidence conclusion.

# AI Usage

An OpenAI topology research agent developed the surjective attaching-map adjustment and the height induction.

# AI Reviewers

An independent OpenAI coordinating agent checked the precise scope of Barmak’s question and definition, the finite-model input, and the surjectivization and induction.





Barmak, Jonathan A. 2011. *Algebraic Topology of Finite Topological Spaces and Applications*. Vol. 2032. Lecture Notes in Mathematics. Springer. <https://www.maths.ed.ac.uk/~v1ranick/papers/barmak2.pdf>.





Kukieła, Michał J. 2013. “The Main Theorem of Discrete Morse Theory for Morse Matchings with Finitely Many Rays.” *Topology and Its Applications* 160 (9): 1074–82. <https://doi.org/10.1016/j.topol.2013.04.025>.




