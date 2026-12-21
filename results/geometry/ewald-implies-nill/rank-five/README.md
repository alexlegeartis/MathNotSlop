# A rank-five obstruction to convex Ewald basis extraction

Alexey Kravatskiy · Research led by OpenAI Dot

The [dimensions three and four note](../README.md) uses the following
convex implication: if the lattice points of an origin-symmetric convex
set generate the lattice, they contain a lattice basis. The implication
fails in rank five, even for a terminal Fano polytope.

The example first contains a basis at dilation \(6/5\). Every containing
lattice polytope of primitive facet heights at most four contains that
basis in its symmetric part; height five is sharp for this example.
This does not disprove the conjectures of Ewald or Nill, and \(6/5\) is
not asserted to be a general rank-five bound.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [BibTeX](citation.bib)
- [Exact finite check](check.py): run `python3 check.py` (Python 3.9+).
  It checks the quotient coordinates, knots, dilation witness, and all 60
  polar vertices. The analytic proof does not depend on this census.

Build with `latexmk -pdf -halt-on-error note.tex` from this directory.
