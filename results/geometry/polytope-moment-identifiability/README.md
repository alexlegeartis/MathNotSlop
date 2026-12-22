# Moment Identifiability of Polytopes with Few Facets or Vertices (2013)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

[Rademacher's workshop question, slide 18](https://www.math.ucdavis.edu/~lrademac/presentations/paloalto2013.pdf#page=18) asks whether a dimension-independent moment order identifies polytopes with a polynomial number of facets or vertices. For each \(d\ge2\) and \(m\ge d+1\), we construct noncongruent \(d\)-polytopes with exactly \(m\) facets and \(m\) vertices. Their normalized uniform moments agree through degree \(m-d+1\) and first differ at degree \(m-d+2\). This is an identification lower bound, not a reconstruction upper bound.

## Original question

> Injectivity of polytopes with poly(n) (say, “n²”) facets (or vertices) from first “100” moment tensors.

[Rademacher (2013), slide 18, Question 1](https://www.math.ucdavis.edu/~lrademac/presentations/paloalto2013.pdf#page=18)

## Related Work

Inverse-moment and stability results address positive reconstruction questions, but do not give the dimension-independent identification asked here. The UnsolvedMath note gives a parameter-count lower bound and discusses a scale obstruction. Our conclusion concerns exact normalized uniform moments, not stability with approximate data.

## AI Usage

OpenAI Dot developed the rotated and stretched polygon construction. An OpenAI Dreamer proposed replacing the product lift with successive pyramids and derived the graded moment formula and the first separating moment.

## AI Reviewers

An independent OpenAI reviewer checked the source question, the normalized pyramid law, the vertex and facet counts, the apex-based noncongruence argument, and the degree-$N$ separation.
