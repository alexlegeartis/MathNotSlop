# A Hexagonal Torus with Four Nonconvex Faces

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 5.7, p. 33 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=13). Must every acoptic hexangulation of the torus have at least six nonconvex faces?  
**Answer:** No. A triangular tunnel through a convex polytope gives nine hexagonal faces, five convex and four nonconvex. No pair of faces has disconnected intersection.  
**Status:** Explicit rational counterexample. This answers the conjecture without determining the minimum number of nonconvex faces.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Checker](verify.py)

Run `python3 verify.py` without optimization. The checker uses only the standard library. It computes all vertices by rational arithmetic, verifies the tunnel sections, and reconstructs the nine face cycles and their reflex corners.
