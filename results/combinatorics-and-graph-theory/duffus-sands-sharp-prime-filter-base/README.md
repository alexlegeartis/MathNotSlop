# Equality and fixed-rank asymptotics for the Duffus–Sands inequality (1999)

Note 1243. Alexey Kravatskiy. First published 24 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We revisit the optimal exponential base in the Duffus–Sands prime-filter inequality for finite distributive lattices. Both original questions were answered and Lean-verified by Jaime Nistal with OpenAI Codex on 4 December 2026. Adopting his analytical residual-chain proof, we identify the equality cases at the sharp base: Boolean lattices and a single nine-element lattice. We also give a fixed-rank asymptotic: if $c_n$ is the infimum of sufficient bases greater than one for lattices with $n$ join-irreducibles, then $\log c_n\sim 2\log(n)/n$. These companions are distinguished from the prior solutions; we make no firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original question](https://www.math.emory.edu/~dwight/papers/10-DS-Inequality.pdf#page=10) · [Earlier Nistal result](https://conjectures.nist.al/results/duffus-sands-1999/) · [Earlier exact Lean](https://github.com/n1stal/conjecture-lab/tree/b2a017a46a996a4df8485e2711d8e4bac2d78e34/research/duffus-sands-1999/lean) · [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/dd18940d1ac6257b1a2e619c1808abe259e11027/results/combinatorics-and-graph-theory/duffus-sands-sharp-prime-filter-base/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/duffus-sands-sharp-prime-filter-base/note.pdf)

The Lean formalization verifies the actual finite distributive lattice statements using the Birkhoff representation already formalized in Mathlib, the exact normalized ideal counts, the universal threshold, the eventual result, equality and the fixed-rank asymptotic; no external mathematical theorem parameters remain. All 23 accepted modules independently replayed, and all 17 audited declarations use standard Lean axioms (grade A). Nistal’s earlier Lean files for the sharp threshold and eventual statements are explicitly credited above. The present Lean implementation verifies an adopted sharp proof and separate companion results; the earlier Lean code or reported replay was not independently run as part of this verification. No formalization-priority claim is made.

## AI Usage

OpenAI Dot developed the fixed-rank estimate and equality refinement and the present Lean formalization. The sharp universal proof uses the earlier analytical argument of Jaime Nistal with OpenAI Codex, not an independently developed proof of the historical questions.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the primary question and earlier exact proof and Lean artifacts, and independently replayed all accepted modules of this note. This is AI review.
