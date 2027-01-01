# Lean formalization of Note 1982

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Core, Beta, Locality, Compare, Moments, Difference, Peel, Dilation, Ceiling, Jet, Remainder, Germ, Scale, Raw, Exponential, Extend, Propagation, Taylor, Pdf, Assembly, Sample, Cdf, Quasi, Statements, Analytic, Examples, FlatExample, Fractional, Explicit, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

The external input is the classical Titchmarsh convolution theorem; the formalization does not assume the characterization. Taylor.lean adapts Moritz Doll's Mathlib proof. See the [copyright and adaptation notice](NOTICE-Mathlib-Taylor.txt) and the [Apache license](LICENSE-Mathlib.txt).
