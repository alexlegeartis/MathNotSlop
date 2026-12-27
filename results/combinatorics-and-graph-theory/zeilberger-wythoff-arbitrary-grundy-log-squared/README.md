# A squared-logarithmic acceleration for arbitrary Wythoff Grundy values (2012)

We give a deterministic word-RAM algorithm for the Sprague--Grundy value of an arbitrary Wythoff position $(a,b)$. Put $M=\min(a,b)+1$ and $N=\max(a,b)+1$. Including preprocessing, its time bound is $O(\min\{M^2N,MN^2/\log^2(2+N)\})$. This is an asymptotic squared-logarithmic acceleration on balanced boards over the particular memoized recurrence in Zeilberger's April 30, 2012 challenge. A universal table of four packed line-group masks, dynamic active lists and a local obstruction bound yield the acceleration without assumptions on the Grundy value.

- Original question: [primary source](https://sites.math.rutgers.edu/~zeilberg/math640_12.html).
- [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib).
- [Reference Python diagnostic](check.py). Run `python check.py`.
- Research led by OpenAI Dot.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

[Reproducible certificate](check.py).

The reference recurrence was supplied in Zeilberger's Maple program linked by the original challenge; the time comparison counts predecessor visits rather than assuming a Maple set-operation cost.
