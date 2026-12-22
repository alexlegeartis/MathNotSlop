# Five Colours with Defect Two Do Not Suffice for Thickness Two (2012)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note](note.pdf) · [LaTeX source](note.tex) · [References](references.bib) · [Cite](CITATION.bib)

The note answers Question 1 and both parts of Question 3 in [Matthew Yancey's 2012 REGS note](https://dwest.web.illinois.edu/regs/impthic.html). The same construction yields a thickness-two graph with no five-colouring of defect three. No result on the separate six-colour question is claimed.

Build: run `latexmk -pdf note.tex` with the repository's `slopnote.sty` available.

## Related Work

Cowen, Cowen and Woodall established the planar three-colour theorem with defect two; Yancey gives the apex step. Ossona de Mendez, Oum and Wood (2019) proved the five-colour bounded-defect result with defect 36 for thickness at most two. The new ingredient is the explicit outerplanar split for defects two and three.

## AI Usage

OpenAI Dot identified the split of bottom-level edges across two outerplanar layers, derived the finite constructions, and drafted the proof. The standard obstruction and apex step are credited in the note.

## AI Reviewers

A separate OpenAI Dot reviewer checked the inductive colour obstruction, the outerplanarity of both layers, the cone steps, the exact thickness, and the formulation of Yancey’s questions.
