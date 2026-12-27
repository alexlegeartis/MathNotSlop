# Exact planar line covers of the icosahedron and dodecahedron (2017)

Research led by OpenAI Dot.

**Status:** Proof, with an exact finite computational certificate. **Original question:** Wolff and Ravsky, Lviv Scottish Book vol. 1, p. 78 (13 October 2017), [manuscript](https://www.math.lviv.ua/szkocka/images/1/image78.jpg), [MathOverflow restatement](https://mathoverflow.net/questions/302928/straight-line-drawing-of-regular-polyhedra). The joint question asks for the two exact minima; its historical noncash reward was Franconian wine. Present award availability, eligibility and payment are unverified.

The answers are **15 lines for the icosahedron and 9 for the dodecahedron**. These close both published intervals, [13,15] and [9,10], from [Kryven–Ravsky–Wolff (2019)](https://arxiv.org/abs/1709.06965). A lower-bound certificate enumerates sign traces through triangular faces and applies necessary pairwise compatibility tests before an exact-cover search of 318 possible supports. It excludes all covers with eleven non-boundary lines. The dodecahedral drawing uses six rational supporting lines and the three sides of a containing triangle. Both standalone Python programs use exact arithmetic and have been independently replayed.

The earlier [Left to Solve formal statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/77dcfa88ea18dd1bb1318abed10b344fc08772b2/statements/mo-302928.lean) and [proof](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/77dcfa88ea18dd1bb1318abed10b344fc08772b2/proofs/mo-302928.lean) establish the known intervals, rather than the two exact values. We claim an independently reviewed mathematical proof, not a new Lean formalization, human peer review or a prize receipt.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Icosahedral verifier](verify_icosahedron.py) · [Dodecahedral verifier](verify_dodecahedron.py).
## Reproduction

Use Python 3.10+ with only the standard library, leaving assertions enabled. Run `python3 verify_icosahedron.py` and `python3 verify_dodecahedron.py`. Expected exact output: 318 support sets, 5616 variants, 25878 incompatible pairs, 112463 recursive calls; 20 vertices, 30 edges, 9 lines, crossing-free.
