# Twofold Simplicity Implies Simplicity for Transformations

**Alexey Kravatskiy · OpenSmallProblems · 15 December 2026**

[Paper (PDF)](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex)

**Question.** Does twofold simplicity imply simplicity of all orders? See [del Junco and Rudolph (1987), p. 552](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A4B23242BB5FD215EFD7DE2A4640D50A/S0143385700004193a.pdf/on_ergodic_actions_whose_selfjoinings_are_graphs.pdf#page=22).

**Answer.** Yes for a single invertible ergodic probability-preserving transformation on a standard probability space. There is no abelian or discreteness assumption on its centralizer.

**Proof via reduction.** We extract four exactly commuting maps in each row of an array on a compact-group quotient. Maps in different rows commute too. A minimal nonproduct subrow gives the initial laws used in [the ordered-array argument of OpenAI, §§3–7](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/build/sections). We use this part of the preprint as an external mathematical input, not just its theorem on powers of one transformation. [Glasner, Host and Rudolph](https://doi.org/10.1007/BF02801575) give the passage from threefold simplicity to all orders in the weakly mixing case.

The result concerns transformations, not general group actions. It does not settle whether every weakly mixing zero-entropy transformation has only product pairwise independent joinings. The external array implication is explicitly stated in OpenAI’s [initial_correlation_zero](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Dynamics/MultipleMixing/WeakLimits.lean#L15-L48) with [these hypotheses](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Dynamics/MultipleMixing/Arrays.lean#L71-L78). Our reduction is a written proof, not a Lean formalization.
