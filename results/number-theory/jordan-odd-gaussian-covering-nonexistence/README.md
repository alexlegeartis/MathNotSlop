Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/)

# The nonexistence of odd distinct covering systems in the Gaussian integers (1967)

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean proof and reproduction guide](lean/README.md) · [Arithmetic check](verify.py)

Alexey Kravatskiy

Research led by OpenAI Dot.

**Result.** For any finite family of residue classes in $\mathbb Z[i]$ with pairwise nonassociate odd nonunit moduli, some Gaussian integer belongs to none of the classes. This answers [Jordan’s Question 2, p. 517](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A3FC168C7FB2CDC11FFE4877EDFBE445/S0008414X00054511a.pdf/div-class-title-covering-classes-of-residues-div.pdf#page=4) negatively. The ordinary integer case is a separate question. The current status of Jordan’s historical \$25 offer is unconfirmed.

**Proof.** We adapt the conditional comparison of [Dai, Li, Li and Yi, §2.2](https://arxiv.org/pdf/2611.15110v1#page=6) to Gaussian prime ideals. A periodic sieve bounds the tail using only elementary arithmetic. The resulting probability law gives the union of the classes mass below $0.973$.

**Verification.** [Jordan.jordan_question_two](https://github.com/alexlegeartis/MathNotSlop/blob/67546ee6e7d8b291d2afa360e4c34d99e7b4a49d/results/number-theory/jordan-odd-gaussian-covering-nonexistence/lean/Jordan.lean#L110-L121) proves the full statement in Lean 4.29.0. The [verification guide](lean/README.md) gives the toolchain, commands, axiom output and correspondence with the paper.

**AI Usage.** OpenAI Dot led the original research. OpenAI Codex formalized the proof, simplified the tail and revised the note.

**AI Reviewers.** A separate OpenAI Dot reviewer checked the original proof and calculation. Lean checks the revised proof.

## Lean replay

Lean 4.29.0 verifies the full nonexistence theorem for finite odd, pairwise nonassociate Gaussian covering systems. [Lean statement and replay instructions](lean/README.md).
