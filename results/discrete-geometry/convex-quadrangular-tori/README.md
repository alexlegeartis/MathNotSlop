# How Many Convex Quadrilaterals Can Form a Torus?

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 3.2, p. 24 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=4) predicts that neither ten nor eleven convex quadrilateral faces can form an embedded polyhedral torus.  
**Answer:** Ten is impossible, but eleven is possible. Together with their Proposition 3.1, the possible numbers are exactly nine and every integer at least eleven.  
**Status:** Proof by a square-grid argument and an explicit rational counterexample. The proof uses short sign and weight tables that can be checked by hand. The example has degrees three, four and five. This is distinct from Szilassi’s degree-four problem, where faces need not be convex. The lower bound here does not treat nonconvex faces with disconnected pairwise intersections.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact checker](verify.py)

Run `python3 verify.py` without optimization. Only the standard library is needed. The program checks all vertex links, both proof tables, all 55 face pairs and, independently, all 231 pairs of triangles after subdivision.
