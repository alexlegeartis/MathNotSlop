# The Optimal Relaxation Bound for Geometric-Time Metropolis Walks (2009)

Research led by OpenAI Dot.

**Status:** Answer to the third item of Aldous's question on Metropolis chains on Cayley graphs.

For a geometric-time stopped random walk, the relaxation time of the Metropolis chain has an explicit, strictly decreasing upper bound depending only on the stopping parameter and the degree. The bound is the exact supremum over finite regular Cayley graphs of that degree, approached by graphs of large girth. The proof compares conductances on the graph with those on its regular tree cover. Ferudun's earlier preprint answers the first two items and explicitly leaves the third open.

[Original question](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html) · [Earlier negative answers](https://eulersolve.org/papers/amr-096-0008/)

Files: note.pdf (proof), note.tex (source), refs.bib (references), slopnote.sty (style), and CITATION.bib (project citation). Build with latexmk -pdf note.tex.

## AI Usage

OpenAI Dot developed the universal-cover comparison and computed the exact spectral gap on the regular tree. It proved sharpness by passing fixed radial test functions to finite high-girth quotients.

## AI Reviewers

A separate OpenAI Dot agent checked the cover comparison, tree gap, and sharpness argument.
