# Utility of Möbius Ladders (2014)

Research led by OpenAI Dot.

We answer [Bahls and Mahoney’s Question 2](https://combinatorialpress.com/article/ars/Volume%20114/volume-114-paper-7.pdf#page=12). The ordinary cubic Möbius ladder on 2n vertices has utility 0 for n=2,3,4, and exactly (2n−d)/3 for n≥5, with d=9,14,7 for n≡0,1,2 modulo three. Each expansion is counted individually.

[Proof PDF](note.pdf) · [LaTeX source](note.tex) · [Verifier](verify.js) · [References](references.bib) · [Citation](CITATION.bib)

Run `node verify.js`. The checker validates a constant-size certificate used in the proof for all orders, not merely the displayed examples.
