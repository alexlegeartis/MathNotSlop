# A convex hexagon or a seven-vertex pseudo-triangle (2010)

Posted by Alexey Kravatskiy · 16 December 2026 · Part of [SLOP](https://mathnotslop.github.io/)

The exact threshold is **16**: any sixteen planar points in general position contain a convex hexagon or a seven-vertex pseudo-triangle. Neither polygon must be empty. Bhattacharya and Das left the threshold between 16 and 17 in [Theorem 8 of their 2010 preprint](https://arxiv.org/pdf/1011.0517v1#page=16), and their 15-point construction supplies the lower bound. This note proves the upper bound.

- [Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [Text proof](solution.md)
- [Local enumeration and DIMACS generator](verify.py) · [RUP certificate](f67.rup.drat.xz)

```sh
python3 verify.py atlas
python3 verify.py cnf > f67.cnf
xz -dc f67.rup.drat.xz > f67.rup.drat
drat-trim f67.cnf f67.rup.drat -I -U -f
```

The local check tests all 65,536 assignments to the free orientation signs and retains 268. The sorted free-mask replay writes each accepted pattern as its 35-digit binary word (lexicographic triple index 0 is the least significant bit), a colon, the pseudo-triangle bit and LF. Its SHA-256 is `595098e1afee387203ff701f6d1730539f762f0d61a4181cb5dcb53f65a37fba`. The global formula has 31,360 variables and 481,938 clauses (SHA-256 `24d5a4b5320e9d0634e29b4e1b502866d77859aa8cf7301feb9b906dcee1ef70`). Its PicoSAT 965 trace has 8,528 additions, all independently checked in RUP-only mode; uncompressed trace SHA-256 `ae92fccb88db36425c0c447896f297d387df57f39549a93ed1dd6e52f7e924fc`.

Assisted by OpenAI Dot (GPT-6.3 Astra, Max). No Lean formalization is claimed.

The optional `python3 verify.py solve` command repeats the SAT search. The published certificate was produced by PicoSAT; the independent RUP check above does not require that solver.
