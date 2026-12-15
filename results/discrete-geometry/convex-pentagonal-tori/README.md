# The Face Numbers of Tori with Convex Pentagonal Faces

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 4.2, p. 27 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=7). Can an embedded polyhedral torus with convex pentagonal faces have fourteen faces or fewer than twelve?  
**Answer:** Fourteen is possible; fewer than twelve is impossible. With Proposition 4.1 of the same paper (pp. 25 and 27), this gives exactly the even face numbers $F\ge12$.  
**Status:** Explicit rational construction for fourteen. The lower bound uses a finite enumeration of the six candidates with ten faces, followed by a geometric obstruction. Nonconvex pentagons are outside the statement.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Checker](verify.py)

Run `python3 verify.py` without optimization. Only the standard library is needed. The checker recovers the two convex polytopes from the inequalities by exact rational arithmetic. It also generates the complete dual census, prints the six primal face lists and checks the sign identifications and exceptional orbit used in the proof.
