# Lean formalization of Note 1909

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: DiskBound, RealBounds, Chain, DiskPick, HolDisk, Modulus, Slack, Propagate, Quantitative, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

Milman–Pettis is already formalized over real and complex scalars in [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/2f0f7a37c2b2e55ab5031d3ca9d21aeac34ea60e/TauCeti/Analysis/Convex/Uniform/Basic.lean#L147) and over real scalars in [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/d2c94a28c46fcfda4e2b6ccf297a23a39e0bca9b/lean/TopologyByExample/Theorems/Banach/Reflexivity/UniformConvex.lean#L138). [ATLAS](https://github.com/Deicyde/atlas-lean/blob/80707e775743ce01792376319d52a219f74289c9/MathlibExt/Analysis/FunctionalAnalysis/MilmanPettis.lean#L245) (5 October 2026) also formalizes the same real/complex bidual evaluation theorem. We did not import or replay these earlier proofs.
