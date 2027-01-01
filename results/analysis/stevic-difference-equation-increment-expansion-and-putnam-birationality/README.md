# Two difference-equation questions of Stević (2007): asymptotic increments and generic nontriviality

Note 1783 · Alexey Kravatskiy · Research led by OpenAI Dot

First published 26 December 2026; revised 1 January 2027.

We prove a controlled five-term asymptotic expansion for every positive solution of Stević's critical recurrence (Open Problem 7.1, 2007). We also give a birational proof of generalized Putnam nontriviality (Conjecture 8.2): almost every positive initialization avoids unity forever under both index conventions. Szalkai (2008) stated a more general avoidance result, but its proof has a gap.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/0fe57628aa07d4d3e7e938b628228565c95b42cc/results/analysis/stevic-difference-equation-increment-expansion-and-putnam-birationality/lean) · [Mathlib license and relocation notice](lean/NOTICE-Mathlib.txt)

[Open Problem 7.1, p. 16](https://downloads.hindawi.com/journals/ddns/2007/056813.pdf#page=16) and [Conjecture 8.2, p. 18](https://downloads.hindawi.com/journals/ddns/2007/056813.pdf#page=18) of Stević (2007) concern the actual five-term expansion and generic nontriviality. Both are formally verified without additional mathematical hypotheses (A). The earlier forbidden-sequence statement of Szalkai (2008) includes the latter; its Lemma 3.3 is false as printed, and the present argument independently proves the precise Putnam family. We do not claim chronological priority or a separate historical count for the previously asserted avoidance result. No convergence claim for the smaller literal base, no uniform-in-r estimates. The original Mathlib modules and Apache license are preserved.


## Verification

The Lean formalization verifies both theorems without additional mathematical hypotheses, including the positive initializations, eventual monotonicity and divergence, the five-term expansion with actual remainder, the indexing shift and the all-positive coefficient construction. It also checks the nonvanishing determinants, preservation of algebraic independence, the actual rational recurrence for both base-sum conventions and the dense conull set of initial values. The proof of polynomial zero-set nullity uses line restriction and Fubini, not an external theorem input. All twenty-six modules were independently replayed and the thirteen reported conclusions use only standard Lean axioms.

The multivariate-polynomial extensionality modules are taken from Mathlib, with one import relocated. The general polynomial zero-set nullity theorem has also been formalized separately in [PaperLib](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/MeasureTheory/Constructions/PolynomialZeroSet.lean#L113) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/1c761abf339ca65af9ac3885da14b8ddf178363e/TauCeti/MeasureTheory/Measure/MvPolynomialZeroLocus.lean#L108); neither development is imported to establish the recurrence results here.

## AI Usage

OpenAI Dot developed the two arguments, searched the related literature and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source questions, proof, formal statements and dependencies, independently replaying the modules. This is not human peer review.

## Revision history

The same increment argument now uses a cubic expansion at the current iterate and explicit telescoping bounds; the nontriviality proof gives uniform determinant witnesses and a direct polynomial-null-set argument. The conclusions are unchanged, and the earlier forbidden-sequence result and its proof gap are identified. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/0516e3a8385ecdca4fb5ad12744fa6ed235f3b32/results/analysis/stevic-difference-equation-increment-expansion-and-putnam-birationality/note.pdf).
