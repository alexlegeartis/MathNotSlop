# A compact one-dependent Markov chain with separated jumps (2017)

Note 165

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

We prove that a stationary Markov chain on a countable compact metric space can have a continuous transition density, exact mixing after two steps from every state, and all jumps of length at least one. This answers the 2017 question of Holroyd, Hutchcroft and Levy. The construction cancels mixed moments along a forest and uses deterministic finite-field signs to ensure nonnegativity. Siyuan Li (2026) gives a related construction on a compact infinite product.

[Original question, preprint §9 and §11(iv)](https://arxiv.org/pdf/1706.09526v1#page=40) · [Accepted manuscript, §10(iii)](https://api.repository.cam.ac.uk/server/api/core/bitstreams/0f082b12-324c-44d3-af78-e125a1e957ee/content#page=48) · [PDF](note.pdf) · [Proof](proof.md) · [Legacy proof path](solution.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/a18475f48f26ae297f88fb2b870455cec94d2c68/results/analysis/compact-markov-chain/lean)

## Related work

The original repository proof, recorded on 15 December 2026, canceled moments on two binary forests using a regular simplex (from the Haar contrast matrix) and random signs. Siyuan Li [3] gives another affirmative answer using signed coordinate roots, binary forests and deterministic quadratic signs; his state space is a compact *infinite product* of finite sets. His construction has a continuous density in $[0,2]$. His first observed [repository version](https://github.com/SatoriYoukai/compact-markov-chain/commit/eb2c5e418f2336b52c061a4c758198bfa42886d7) is dated 20 December 2026, and the linked Hexagon version appeared on 21 December.

The present revision of 1 January 2027 uses signed coordinate roots and quadratic signs as in Li's proof, but retains the countable compactification of the December 15 construction. The full 64-ary layer words, the $\mathbb F_8$ block bound and direct finite-support moment cancellations differ from Li's binary product and truncation argument. The recorded dates concern repository versions, not priority of circulation; we make no assertion about dependence between the proofs.

Li's earlier [Lean development](https://github.com/SatoriYoukai/compact-markov-chain/blob/ba7ee9fcee2e440e09b9a8ae9eae3a8ba7cb36ba/lean/CompactMarkov.lean) proves a limiting kernel with positivity, color zeros and row, column and two-step integral identities under finite forest, feature and expansion hypotheses, with the concrete state realization and path construction in the paper. We do not import that development.

## Verification

The Lean formalization verifies the explicit countable compact state space, its full-support Borel probability, the continuous nonnegative density, all same-color zeros, both unit integrals, universal two-step mixing and separated jumps, without additional mathematical premises. It proves all finite-field sign identities, moment cancellations and uniform bounds. The single external input for the path extension and the full theorem is the standard two-sided stationary Markov construction for an invariant probability and Borel probability kernel on a Polish space [5, §4.1.2]. It supplies the path law and the usual conditional future-event formula, not the desired independence or jump bound; these and the color-process conclusion are proved in Lean. All 27 modules were independently replayed successfully; the 11 reported declarations use only standard Lean axioms. No claim is made that the earlier Haar/simplex or random-sign proof was also formally replayed.

## AI Usage

OpenAI Dot developed the construction and revised the proof and formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, argument, earlier results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

Signed coordinate roots and deterministic finite-field block phases replace the simplex from Haar contrasts, binary branching and random signs in the original proof. The actual compact kernel is verified without external assumptions; the path law uses the standard Markov extension. The original conclusions remain unchanged. The related December 2026 proof by Li is credited. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645/results/analysis/compact-markov-chain/note.pdf).
