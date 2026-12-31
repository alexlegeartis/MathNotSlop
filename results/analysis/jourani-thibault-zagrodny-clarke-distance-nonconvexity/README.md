# Singleton Clarke distance subdifferentials without convexity (2013)

We answer negatively [the question of Jourani, Thibault and Zagrodny](https://jourani.perso.math.cnrs.fr/JFA-JTZ.pdf#page=45) (2013 proof version, after Corollary 4.6; [journal version](https://doi.org/10.1016/j.jfa.2013.11.008), 2014). The squared distance to an ellipsoid boundary defined by a uniformly positive bounded self-adjoint operator on a nonzero real Hilbert space has singleton Clarke subdifferentials everywhere exactly when the top spectral value is not an eigenvalue. This yields bounded, norm-closed, real-analytic nonconvex examples and a characterization of the nonproximal locus.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/3c4d6a3ef58de6eebeacb4a8288779f8e20d8d04/results/analysis/jourani-thibault-zagrodny-clarke-distance-nonconvexity/lean)

Grade B: all nine frozen Lean modules independently replayed. Two explicit established external theorem inputs are weak sequential compactness of bounded Hilbert-space sequences and the Clarke derivative support formula; only the first is needed for the counterexample. The checked analytic split regular-level result is complemented by the explicit analytic chart in the text, not a separately formalized manifold chart. No assertion of everywhere Fréchet differentiability or solution of the Chebyshev-set problem.

Research led by OpenAI Dot. First published 27 December 2026; revised 31 December 2026.
