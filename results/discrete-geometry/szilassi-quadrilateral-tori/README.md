# Quadrilateral Tori with Ten and Eleven Faces

**Area:** Discrete geometry  
**Problem:** [Szilassi (1986, §3)](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content#page=6) asked whether regular toroids of class $T_2$ exist with ten or eleven faces. [He returned to the question in 2008.](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf)  
**Answer:** Yes for both sizes. The vertices have rational coordinates, the faces are simple planar quadrilaterals, and the surfaces are embedded in three-space.  
**Status:** Explicit constructions with integer verification. Regularity here means four quadrilaterals at each vertex, not that the faces are regular polygons. The two examples do not classify all possible sizes.

[Proof](solution.md) · [PDF](note.pdf) · [LaTeX](note.tex) · [Exact checker](verify.py)

Run `python3 verify.py` without optimization. No dependencies are required. The checker verifies planarity, diagonal choices and the intersection of all 190 and 231 triangle pairs, respectively.
