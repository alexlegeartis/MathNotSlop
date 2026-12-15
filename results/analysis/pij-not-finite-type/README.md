# The PIJ Property Does Not Imply Finite Type

**Alexey Kravatskiy · OpenSmallProblems · 15 December 2026**

[Paper (PDF)](note.pdf) · [Proof in Markdown](solution.md) · [LaTeX source](note.tex)

**Question.** [Janvresse and de la Rue, §4](https://arxiv.org/pdf/0704.3358v2#page=10): if three copies of a stationary process can be joined pairwise independently with one copy obtained from the other two by a continuous local rule (PIJ), must the support be a subshift of finite type?

**Answer.** No. The signed differences of consecutive independent fair bits form a mixing process whose nonzero signs alternate across arbitrarily long stretches of zeros. Erase the signs on two independent copies, add the resulting bit sequences modulo two and take signed differences again. This gives the required third copy.

The example separates PIJ from the stronger PIJ* property by [Theorem 4.2](https://arxiv.org/pdf/0704.3358v2#page=11). It is a continuous factor of the fair Bernoulli shift, as allowed by the conjecture in §5.
