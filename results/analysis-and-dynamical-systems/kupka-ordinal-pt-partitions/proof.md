# Proof: Kupka's pt-space question

The complete self-contained proof, exact source question, and independent AI review disclosure appear in [note.tex](note.tex) and [note.pdf](note.pdf).

The obstruction is a closure-bound diagonal argument. For a hypothetical semiopen compact-closure partition of an uncountable regular ordinal $\kappa$, bound the closure of the cell assigned to $\beta<\kappa$ by $h(\beta)<\kappa$. Choose strictly increasing $\alpha_n$ with $\alpha_{n+1}>\sup_{\beta<\alpha_n}h(\beta)$. At $\delta=\sup_n\alpha_n<\kappa$ the semiopen cell must contain some $\beta<\delta$, but $h(\beta)<\delta$, a contradiction.

For arbitrary ordinal $\alpha$ with uncountable cofinality $\lambda$, a tail of type $\lambda$ is a clopen restriction and yields the same obstruction. When no such tail exists, take continuous cofinal points $\gamma_\eta$ with $\gamma_{\eta+1}\ge\gamma_\eta+\lambda$. Compact clopen blocks $(\gamma_\eta,\gamma_{\eta+1}]$ miss just the boundaries $\gamma_\xi$ at limit indices. Reserve isolated points $\gamma_\eta+\omega\xi+1$ for each $\eta<\xi$, with $\xi$ a nonzero limit index. The unreserved bulk in each block is compact regularly closed; the reserved points assigned to any fixed $\xi$ are regular open, since their immediate successors are unreserved. Adding their limit $\gamma_\xi$ gives a regularly semiopen compact-closure cell. Together all cells form a partition.

Successor and countable-cofinality ordinals have compact clopen partitions. Thus the criterion is sharp.
