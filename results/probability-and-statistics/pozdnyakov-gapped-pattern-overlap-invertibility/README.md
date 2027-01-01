# Nonsingularity of the overlap matrix for gapped patterns (2008)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 30 December 2026; revised 1 January 2027.

We prove that the reduced overlap matrix introduced by Pozdnyakov (2008) for the waiting time of a two-box gapped pattern in an i.i.d. sequence is nonsingular. This proves his solvability conjecture in Remark 4.1 and gives uniqueness. A finite-state maximum principle forces the normalized signed capital of a kernel vector to vanish on every history up to first occurrence; isolating the first entrant then gives a triangular system. The argument applies to the discounted matrix and to the refined suffix marking without the original subword restriction.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/6888996faec32e0a8afc240b49f1dcfb574c9e64/results/probability-and-statistics/pozdnyakov-gapped-pattern-overlap-invertibility/lean)

[Pozdnyakov, Remark 4.1, p. 6 of the author’s manuscript](https://vladimir-pozdnyakov.github.io/papers/gap1.pdf#page=6) asks for solvability of the reduced two-box overlap system. The theorem gives nonsingularity for every positive discount at most one with both marking conventions. Earlier methods for waiting-time distributions are credited separately. It does not assert a general multi-box/Markov-dependent solution.

## Verification

The Lean formalization verifies the exact finite alphabet, positive normalized probabilities, admissible histories and both template conventions. It proves the terminal overlap and nonsingularity for every positive discount at most one, the unique solution for every right-hand side, and the waiting-time identity through finite i.i.d. truncated expectations and their supremum. The exact example is verified for the underlying scenario classes and corrected overlap entries and stakes. No additional mathematical assumptions are used. Twenty-two modules were independently replayed; twenty-two axiom reports use only standard Lean axioms. The probability generating function at positive discount is not separately formalized.

## AI Usage

OpenAI Dot developed the kernel argument, revised finite-state proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, numerical example and formal coverage, independently replaying twenty-two modules. This is not human peer review.

## Revision history

This revision replaces the stopped-martingale argument by a finite-range maximum principle and makes the first-entrant reduction and both marking conventions explicit. It adds a check of the source example, noting an interchange in the author's manuscript that leaves the stakes and mean unchanged. The theorem is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a69152a2aef7297460a6634376c524ae6dabd090/results/probability-and-statistics/pozdnyakov-gapped-pattern-overlap-invertibility/note.pdf).
