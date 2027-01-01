# Quadrilateral tori with ten and eleven faces (1986)

Note 137. Explicit rational-coordinate ordinary regular toroids of Szilassi class T₂ with ten and eleven quadrilaterals, four edges and four faces at each vertex, nine distinct vertices in every local face star, and no overarching faces. Some faces are concave. This answers the two cases in [Szilassi 1986, §3 p.74](https://upcommons.upc.edu/server/api/core/bitstreams/28a0151b-bc99-4b71-b496-e342af1dbb25/content#page=6) and [2008, p.459](https://archive.bridgesmathart.org/2008/bridges2008-459.pdf#page=1), not the separate convex-face conjecture of Grünbaum and Szilassi (2009). Their 2009 overarching examples, Seamons's October 2026 nonequivelar eleven-convex-face example and Marshall's October 2026 strictly convex ten-face obstruction are credited in the note.

- [PDF](note.pdf)
- [Matched proof](solution.md)
- [Bibliography](refs.bib)
- [Exact integer checker](verify.py)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/discrete-geometry/szilassi-quadrilateral-tori/note.pdf)
- [Lean formalization (Grade B) and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/00af31c41d69dd1c729b73668ddddd74835afaaa/results/discrete-geometry/szilassi-quadrilateral-tori/lean)

First published 15 December 2026; revised 1 January 2027. Both actual constructions and their geometry, topology, face disks and ordinary-body conditions are covered by the formal proof, with two explicit established mathematical inputs: classification of finite closed connected orientable surfaces at Euler characteristic zero and separation of compact connected embedded hypersurfaces. Surface theorem alone uses the first. All twenty-eight exact modules independently replayed. The prior integer checker (run with Python without -O) additionally checks all quadruples and arbitrary triples; the concavity calculations in the note are separate exact rational checks rather than formal claims. No proof purported for other face counts, for all non-overarching maps or for the strictly convex case.
