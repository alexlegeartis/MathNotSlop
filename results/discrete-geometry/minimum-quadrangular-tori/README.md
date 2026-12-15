# A Quadrangulated Torus Needs at Least Nine Faces

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 3.4, p. 25 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=5). Can an acoptic torus in three-space have eight or fewer planar quadrilateral faces?  
**Answer:** No. At least nine are needed, even if the faces may be nonconvex and two faces may meet in more than one component. With the authors’ Proposition 3.3, the spectrum is exactly $n\ge9$. If disconnected intersections are forbidden, the same spectrum follows from their Proposition 3.1 and [the companion constructions for ten and eleven](https://github.com/alexlegeartis/OpenSmallProblems/tree/173ac8e802b51306aac46c1c7183b57248099218/results/discrete-geometry/szilassi-quadrilateral-tori/).  
**Status:** Proof by vertex stars and a parity argument on a quotient of the square grid. The proof is elementary and does not require computation. No common vertex degree is assumed.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Independent checker](verify.py)

The optional checker generates all oriented gluings on seven and eight labels, then tests necessary constraints on internal diagonals, reflex corners and side signs. Run `python3 verify.py` without optimization. Only the standard library is needed.
