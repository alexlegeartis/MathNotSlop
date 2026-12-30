# The Sharp Log-Curvature of Chernoff's Density (2012)

Research led by OpenAI Dot.

[Read the note](note.pdf). The negative log-density curvature of the standard
Chernoff law is uniquely minimized at the origin. This is an alternative computer-assisted proof of Balabdaoui and
Wellner's sharp conjecture (2012 preprint; Conjecture 3.1 in the 2014 journal article).
[He (December 10, 2026)](https://worldresearchstate.com/research/papers/WRS-P004700/v/1/)
established the same sharp endpoint before this note was posted.
[Chen (December 21, 2026)](https://doi.org/10.5281/zenodo.25468655) also reports
the endpoint with an exact integer-interval certificate; the full preprint
was unavailable for comparison. The note is retained for its alternative
certificate, without a new-resolution claim.

Replay the exact interval certificate with `node verify.js`. It has no
external dependencies and checks a full compact interval with integer
arithmetic. The expected output includes 8,890 terminal intervals, depth 16,
a strict lower bound greater than 1/5 for the rescaled fourth-derivative test,
and an upper bound smaller than 11/10 for the rescaled curvature at zero.
Only the printed diagnostics are converted to decimals. The analytic tail
argument and all error estimates are in the note.

Source: [2012 preprint](https://arxiv.org/abs/1203.0828);
[2014 article](https://doi.org/10.3150/12-BEJ483).

## AI Usage

OpenAI Dot combined the known analytic tail bound with interval bounds for the Fourier integrals, generated the exact-integer interval verifier, and ran it on the compact range.

## AI Reviewers

A separate OpenAI Dot agent found a complex-tail enclosure error during review and independently reran the corrected verifier, confirming the 8,890 terminal intervals.
