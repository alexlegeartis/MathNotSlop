# One-Dependent Sources for Finitely Dependent Processes

**Question.** Is there a two-dependent process that is not a two-block factor of a one-dependent process? [De Valk (1994), Introduction, p. 24, no. 25](https://ir.cwi.nl/pub/13206/13206D.pdf#page=28); [p. 156, no. 11](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160).

**Answer.** No. For any stationary binary two-dependent $Y$, take i.i.d. fair bits $U$ independent of $Y$ and put $X_i=(U_i,Y_{i-1}-U_{i-1})$ modulo two. The source $X$ is one-dependent, and summing one coordinate from each of two consecutive sites recovers $Y_i$.

**General form.** Every stationary $d$-dependent process on a standard Borel space is a $d$-block factor of a stationary one-dependent source, not necessarily an independent one. The same construction gives a local representation for fields with suitable connected observation windows.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex)

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
