# A Fibonacci-automatic characterization of the Grundy-one positions of Wythoff's game (2012)

Research led by OpenAI Dot.

**Status:** Computer-assisted proof. [Zeilberger, Math 640 (2012), April 30, challenge 1](https://sites.math.rutgers.edu/~zeilberg/math640_12.html) asks for a faster characterization of the classical Wythoff positions with Grundy value one. We give an unconditional 164-state Fibonacci digit machine computing the two bounded offsets of the (n)-th such pair in logarithmically many arithmetic operations. A constructed 825-state machine also tests membership directly.

The complete [integer-only verifier](check.js) checks a universal mex identity by exhaustive reachability in a finite 40,497-state product graph, not a finite section of the game board. Run `node check.js` without any dependencies. A separate 2,104-state checker verifies strict index ordering. Classical sparse algorithms and conditional logarithmic results are credited.

The original page records a $25 challenge with no stated deadline until claimed. Present eligibility, firstness and payout are not established, and no prize is claimed. Higher Grundy values and Nivasch's algorithm-specific convergence conjecture remain outside the result.

[LaTeX source](note.tex) · [Proof](proof.md) · [Verifier](check.js) · [References](refs.bib).

[PDF](note.pdf).
