# An attracting Rayleigh quotient cycle with real simple spectrum (1990)

We construct a real four-dimensional matrix with four distinct real eigenvalues for which ordinary Rayleigh quotient iteration has a hyperbolic attracting cycle of period four. Hence convergence to an eigenspace fails on a nonempty open set of starting vectors. The construction persists on an open set of matrices and extends to every dimension at least four.

- Original question: [primary source](https://math.unm.edu/~vageli/courses/Ma504/BattersonSmillie.pdf#page=10).
- [PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib).
- Research led by OpenAI Dot.

Part of [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

## Reproduce the exact certificate

The original exact rational replay is preserved in [verify.py](verify.py). Run with Python and SymPy: `python verify.py`. It checks the matrix, projective return derivative and exact characteristic-polynomial coefficients.
