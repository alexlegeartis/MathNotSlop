# A Convex Polyhedron with No Facet Covered by Its Folded Neighbors

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [Exact verifier](verify.py) · [Citation](CITATION.bib)

## Original question

[Gjergji Zaimi (18 December 2020)](https://mathoverflow.net/questions/8247/one-step-problems-in-geometry/379204#comment962706_379204) asked whether every convex polytope has a facet covered by its inward-folded neighbors. The operation fixes the shared ridge pointwise. The question extends [Igor Pak's 2012 pyramid theorem](https://problems.ru/view_problem_details_new.php?id=116774), where the base is covered.

## Result

No. A convex hull of six integer points in three dimensions has eight triangular facets, each of which has an interior point outside all three inward-folded neighbors. The proof gives the exact hinge formula and a table of strict signed determinants. This is a covering result, not a constraint on simultaneous motion or on translated copies.

Run the included standalone Python 3 verifier with no dependencies. It checks the eight supporting triangles and all 24 strict inward-fold exclusions using only integer arithmetic.

## AI Usage

OpenAI Dot developed the construction, found the integer coordinates and witnesses, verified the exact signs, and drafted the proof and accompanying verifier.

## AI Reviewers

An independent OpenAI reviewer checked the original question and the full comment thread, and independently replayed the eight supporting-triangle and 24 inward-fold exclusion checks in Python.

The independent review replayed all eight facet checks and 24 strict inward-fold exclusions in Python.
