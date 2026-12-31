# Lean formalization of Note 1004

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Build order: Basics, Curvature, Kernels, Representation, Surplus, Smooth, Envelopes, Lower, Upper, Atomic, Optimal, Source, Exact, RiemannStieltjes, FinePartitions, SmoothIntegrator, GeneralIntegrator, GeneralRS, Original, LiteralSmooth, Main.

See Main.lean for the statements and the Verification section of the note for their scope.

An earlier separate Lean proof of general Riemann–Stieltjes integration by parts is available at [commit 6219df75, HasStieltjesIntegral.by_parts, line 78](https://github.com/Garald1/mathlib-at-ICERM26/blob/6219df7547e0afcb8e38d479357302c8c155a23c/Mathlib/Analysis/BoxIntegral/Stieltjes/IntegrationByParts.lean#L78) (23 November 2026 [PR #7](https://github.com/leanprover-community/mathlib-at-ICERM26/pull/7), open in inspected version). It verifies the general identity, not this exact sharpness question; its code is not imported or replayed here. The present formalization uses actual Mathlib's Stieltjes measures and proves the bridge to tagged sums and the needed identities. Targeted searches did not locate an earlier exact Lean proof of the complete question.
