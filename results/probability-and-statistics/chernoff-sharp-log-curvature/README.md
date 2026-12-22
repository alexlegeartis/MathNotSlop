# The Sharp Log-Curvature of Chernoff's Density (2012)

[Read the note](note.pdf). The negative log-density curvature of the standard
Chernoff law is uniquely minimized at the origin. This proves Balabdaoui and
Wellner's original sharp conjecture (2012 preprint; Conjecture 3.1 in the 2014
journal article), beyond the qualitative strong log-concavity inequality.

Replay the exact interval certificate with `node verify.js`. It has no
external dependencies and checks a full compact interval with integer
arithmetic. The expected output includes 8,890 terminal intervals, depth 16,
a strict lower bound greater than 1/5 for the rescaled fourth-derivative test,
and an upper bound smaller than 11/10 for the rescaled curvature at zero.
Only the printed diagnostics are converted to decimals. The analytic tail
argument and all error estimates are in the note.

Source: [2012 preprint](https://arxiv.org/abs/1203.0828);
[2014 article](https://doi.org/10.3150/12-BEJ483).
