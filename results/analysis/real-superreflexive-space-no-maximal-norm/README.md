# A real super-reflexive Banach space without a maximal norm (2011)

Alexey Kravatskiy  
Assisted by OpenAI Dot  
First published 16 December 2026; revised 31 December 2026.

For every equivalent norm on a separable reflexive real hereditarily indecomposable Banach space without a Schauder basis, the full isometry group is compact in operator norm and can be strictly enlarged by renorming. Applying this to the realification of their complex witness answers the maximal-norm part of [Ferenczi–Rosendal Problem 8.12 (2011), p.37](https://arxiv.org/pdf/1106.5020v1#page=37), [printed p.1826](https://homepages.math.uic.edu/~rosendal/PapersWebsite/Duke%20published%20version.pdf#page=56). The same space has no equivalent almost transitive norm; that part was already answered by [Dilworth–Randrianantoanina, Corollary 2.11](https://arxiv.org/pdf/1310.7139v3#page=7). No unrestricted Banach–Mazur rotation claim.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Proof](solution.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/21159e543a9cc295f92caeea77f3e2e7a0c43941/results/analysis/real-superreflexive-space-no-maximal-norm/lean)

**Verification.** Lean grade B: the exact real-HI theorem and existence result are verified using explicitly typed established mathematical inputs, including Ferenczi's quotient theorem, Ferenczi–Rosendal's operator and subgroup theorems, standard spectral/topological/compact-representation facts and the previously constructed complex witness. The new operator-quotient comparison, compactness and enlargement argument, and real no-basis bridge are checked. All 23 modules independently replayed. See [formal coverage and external premises](lean/README.md).

**Prior work.** Two later manuscripts submitted by Toru Tanaka, [2612.06140v1](https://hexagonmath.org/2612.06140v1) and [2612.06202v1](https://hexagonmath.org/2612.06202v1), report formal complex-HI near-triviality and finitary-group decomposition results. These were published after the original note and before its formalization; neither asserts the entire real-HI result here. The prior code statements are linked in the paper. [Wang's subsequent preprint](https://github.com/Yichenyu19/math/blob/fc8c586a1cd65c1fbe49ad4a937b9dc16e5122ad/preprints/2026-12-30/J0507/J0507-preprint.pdf), present by 30 December 2026, states a stronger theorem for every bounded group on an arbitrary real HI space (Theorem 1.1 and Corollary 1.3); it reports no Lean proof.

**AI Usage.** OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed the mathematical argument. OpenAI Dot then formalized and refined the proof.

**AI Reviewers.** Separate AI reviews checked the paper, prior inputs and formal scope; independent Lean replay verified the 23 modules and axiom reports.
