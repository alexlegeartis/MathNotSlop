# Poonen’s Question on Smooth Hypersurfaces (2007)

**Status:** Proof via reduction using the fixed-field truncated Vojta inequality, supplied by [Theorem A of the pinned OpenAI manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).

For any fixed number field, deciding existence of a rational point on arbitrary varieties is Turing-equivalent to deciding it on smooth projective geometrically integral hypersurfaces in ordinary projective space. This is Poonen's [§12(iii), JEMS 2009, p. 542](https://ems.press/content/serial-article-files/31670?nt=1#page=14), originally [§11(iii) in 2007](https://arxiv.org/pdf/0712.1782v1#page=10). It is distinct from the dimension question in §12(i).

An [earlier preprint by David Ganz (14 December 2026), Theorem 14.1](https://hexagonmath.org/pdf/2612.01836v1#page=82) gives a stronger result for families under a truncated Vojta inequality. Its fixed-input construction also yields the oracle equivalence. The proof here uses paired powers instead of Ganz’s linear-form and valuation argument.

- [Proof](solution.md)
- [PDF](note.pdf) · [TeX source](note.tex)

The effective form of Theorem A strengthens this to a uniform many-one reduction: the algorithm computes an exponent and outputs one smooth hypersurface with the same yes-or-no answer. Neither argument decides the problem without a hypersurface oracle. The reductions are not formalized in Lean.

For projective input, one can also compute a single smooth hypersurface preserving the point set over every extension up to a specified degree (Section 5 of the proof).
