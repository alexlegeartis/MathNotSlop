# Hexagonal Tori of Kepler–Poinsot Type

**Area:** Discrete geometry  
**Problem:** [Grünbaum and Szilassi, Conjecture 6.1, p. 33 (2009)](https://faculty.washington.edu/moishe/branko/BG277%20Toroidal%20complexes.pdf#page=13). Is there a toroidal hexangulation of Kepler–Poinsot type with every number of faces from seven onwards?  
**Answer:** Yes. The construction has rational vertices, pairwise distinct face planes, simple hexagons and no unwanted edge intersections.  
**Scope:** The original definition permits face self-intersections and intersections between different faces. We avoid the former but allow the latter. The torus is the incidence surface, not the geometric union with intersections identified. No acoptic realization or symmetry is asserted.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Checker](verify.py)

Run `python3 verify.py` without optimization. The script checks the two exceptional plane lists, the nine words, the shared prefix order and the starting range of the induction. It uses only the Python standard library.
