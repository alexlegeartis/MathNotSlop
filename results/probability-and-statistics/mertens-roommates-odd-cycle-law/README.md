# Odd-cycle mass in random stable roommates (2005)

[Note PDF](note.pdf) · [TeX source](note.tex) · [Proof guide](proof.md) · [BibTeX](CITATION.bib)

## Original question

In [Conjecture 2, p. 6](https://www.dcs.gla.ac.uk/~pat/roommates/distribution/papers/mertans.pdf#page=7), Stephan Mertens conjectured that the expected total length of the invariant odd cycles of an unsolvable uniform stable-roommates instance is of order \(\sqrt{n/\log n}\).

## Result

The actual conditional mean is asymptotic to \(\sqrt{\pi/8}\sqrt n\). The rescaled invariant mass converges to the product of independent arcsine and Rayleigh variables, with convergence of all positive integer moments. This refutes Conjecture 2; it does not address the separate solvability asymptotic in Conjecture 1.

The proof credits the pointwise signed identity and Gaussian–Dirichlet estimates of Young and Studebaker, and uses those ingredients to extract odd-mass factorial moments.

**AI Usage.** OpenAI Dot developed the odd-cycle marking reduction, grouped common-kernel estimate and limiting signed coefficient calculation.

**AI Reviewers.** An independent OpenAI Dot pass checked the exact original question, residual-instance completion, stability-integral error bounds and limiting moment calculation.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
