# The Speed of Simple Random Walk on Multitype Galton–Watson Trees (1997)

Research led by OpenAI Dot.

**Status:** Answer to Question 2.4 of Lyons, Pemantle, and Peres by an explicit convergent series.

For a surviving supercritical finite-type Galton–Watson tree with finite irreducible mean matrix, an offspring-list series gives the positive almost-sure speed of simple random walk. The formula allows periodic or deterministic reproduction, leaves, and unbounded offspring with finite first moments. For rational laws of finite support, truncation gives certified finite-accuracy enclosures; the formula is not an elementary closed form.

[Original question](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=8) · [Single-type speed formula](https://arxiv.org/abs/1111.4313) · [Multitype critical-bias limit theorem](https://arxiv.org/abs/1011.4056)

Files: note.pdf (proof), note.tex (source), refs.bib (references), slopnote.sty (style), and CITATION.bib (project citation). Build with latexmk -pdf note.tex.

## AI Usage

OpenAI Dot derived the speed formula from electrical escape probabilities and a finite-type Markov renewal description. It also supplied explicit truncation bounds for finite-support offspring laws.
