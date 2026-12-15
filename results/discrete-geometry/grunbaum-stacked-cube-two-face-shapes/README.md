# Two Face Shapes for Grünbaum’s Stacked Cube

**Area:** Discrete geometry  
**Problem:** [Grünbaum, §3(ii) and Figure 6 (2001)](https://faculty.washington.edu/moishe/branko/BG238.Nonequifacettable.polyh.pdf#page=7). Can one rule out a realization of the pictured modified cube without self-intersections in which all triangles are congruent and all quadrangles are congruent?  
**Answer:** No. The pictured stacks admit a rational realization with 60 congruent triangles and 36 congruent parallelograms. The construction works for arbitrary positive odd stack lengths, chosen separately on the six faces.  
**Status:** Explicit counterexample to the proposed obstruction in Figure 6. Neither general classification nor convex realizability is asserted.

[Proof](solution.md) · [PDF with diagram](note.pdf) · [LaTeX](note.tex) · [Exact example checker](verify.py)

## Verification

Run `python3 verify.py` with Python 3.8 or later, without optimization. Only the standard library is used. For the five-step stacks shown in the source, the checker constructs the vertices in integer coordinates, verifies both congruence classes and tests the intersections of all 4,560 pairs of faces by rational arithmetic. The proof does not depend on running the checker.

