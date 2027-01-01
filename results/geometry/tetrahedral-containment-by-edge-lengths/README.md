# An exact edge-length test for fitting two tetrahedra (1991)

Note 795. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

We give an exact criterion for fitting one nondegenerate tetrahedron inside another from their labeled edge lengths, as asked by Croft, Falconer and Guy in 1991. Using the known simplex translation criterion, averaging rotations forces a tied support at a minimum. This reduces both orientation classes to a finite test of real polynomial roots of degree at most eight, including exceptional configurations. General real quantifier elimination already implies decidability; the result here is the explicit low-degree test.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, Problem B1, pp. 50–51](https://doi.org/10.1007/978-1-4612-0963-8_3)
- [Lutwak's simplex translation criterion, pp. 230–231](https://doi.org/10.1007/PL00009342)
- [Chen–Khovanova–Klain, Theorem 2.1 and Eq. (2.3)](https://doi.org/10.1090/S0002-9947-2013-05855-2)
- [Brown, Theorem 2.1, p. 449](https://doi.org/10.1006/jsco.2001.0463)
- [Modern Computer Algebra, 3rd edition](https://doi.org/10.1017/CBO9781139856065)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/15a9af472f90e9693391b8e846d29a6621d7402a/results/geometry/tetrahedral-containment-by-edge-lengths/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/367eaa2e2b79bde350244d4ec1dd4bf4a536536d/results/geometry/tetrahedral-containment-by-edge-lengths/note.pdf)

The revised proof treats both orientation classes, and the proper-rotation-only test applies to specified oriented representatives. The Lean equivalence uses two explicit established algebraic theorem inputs. The finite degree-eight projection and degree-two fiber tests are mathematical exact root-and-sign criteria, not executable or numerical-complexity claims. The supporting edge is an actual facet contact at maximal scaling, not necessarily before scaling.
