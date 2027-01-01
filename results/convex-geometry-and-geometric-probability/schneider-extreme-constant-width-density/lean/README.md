# Lean formalization of Note 1168

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Model, Representation, WidthSemantics, Interior, Selectors, PathFace, Extreme, Firm, Track, Expansion, Uniform, Signs, Mesh, Avoid, Graph, Chart, LiftArc, DenseArc, TrackEst, PairBounds, Sample, SampleNet, ChainBuild, Density, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

## Prior formalization

MattGaiser's [extreme_completion_of_network](https://github.com/MattGaiser/open-math-agents/blob/dbe0a2279dbf9676bf627bdeba08ddf4de74bc3d/proofs/arxiv-2501.16940.lean#L1129) already proves a stronger general network completion lemma than the finite-path case used here. We do not import that code. The density argument here constructs a finite network approximating a prescribed body.
