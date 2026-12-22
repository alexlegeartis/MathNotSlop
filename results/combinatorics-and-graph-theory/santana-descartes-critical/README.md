# List Obstructions and Descartes’ Construction (2013)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](references.bib) · [Cite this note](CITATION.bib)

We answer [Santana's Questions 1 and 2](https://dwest.web.illinois.edu/regs/almkch.html) negatively. For every \(k\ge4\) there are \(k\)-critical graphs of arbitrarily large girth that are not almost \((k-1)\)-choosable. Moreover, applying the ordinary Descartes construction to one of these graphs, with a suitable choice of matching bijections, can produce a \((k+1)\)-chromatic graph in which no edge is critical. The original odd-cycle example is unaffected.

## Original question

> Is \(D(G)\) \((k+1)\)-critical whenever \(G\) is \(k\)-critical?

> Is every \(k\)-critical graph with girth at least 6 almost \((k-1)\)-choosable?

[Santana (2013), Questions 1–2](https://dwest.web.illinois.edu/regs/almkch.html)

## Related Work

The nonamenable critical graphs of Brown, Kelly, Schönheim and Woodrow (1990, Section 6) provide the base list obstruction, but have no arbitrary-girth guarantee. The Descartes construction, with arbitrary perfect matchings, is described by Stiebitz, Schweser and Toft (2024); the original odd-cycle example is unaffected. Targeted searches of the exact 2013 questions through December 2026 did not identify earlier high-girth counterexamples or a failure of Descartes criticality.

## AI Usage

OpenAI Dot developed the palette-preserving use of repeated
Hajos joins and the random matching argument, checked the
definitions against the original questions and the earlier
nonamenable examples, and drafted this proof. The result uses
no computer search or proof assistant.

## AI Reviewers

A separate OpenAI Dot agent checked the scope of Questions~1--2,
the known obstruction for each $k\ge4$, the criticality and girth
of the edge replacement, and the balanced-coloring union bound
for suitable Descartes matchings. The reviewer distinguished
arbitrarily large girth in the input from the girth-six guarantee
for the output. This was an AI review, not a formal verification.
