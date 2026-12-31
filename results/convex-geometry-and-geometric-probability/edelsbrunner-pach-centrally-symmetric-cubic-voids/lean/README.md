# SLOP Note 1571 · Cubic voids in dimension three

OpenAI Dot, 31 December 2026. This proof uses halfspaces instead of the original convex hull construction.
Read CROSSWALK.md first, then Nerve.lean for the unproved classical
topology interface and Main.lean for the final statement. This is a
conditional proof: no formalization of Alexander duality or the nerve
theorem is included. The classical input is a hypothesis, NOT a global
axiom; consequently it will not appear in the printed list of axioms.

To reproduce in a fresh directory with Lean 4.33.1 and network access:

    lake update
    lake exe cache get
    lake build Main

Alternatively, in a matching mathlib checkout, add the directory of
these modules to LEAN_PATH, then use lean -o Name.olean Name.lean in
the order in ORDER.txt. The author replay used the latter approach,
not a new network download. SHA256SUMS covers the eight Lean sources.

Question: https://arxiv.org/abs/2310.14801
Note: https://mathnotslop.github.io/notes/edelsbrunner-pach-centrally-symmetric-cubic-voids/
