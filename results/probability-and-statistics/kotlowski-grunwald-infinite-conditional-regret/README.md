# Infinite Conditional Regret in Regular Exponential Families (2011)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

In [*Maximum Likelihood vs. Sequential Normalized Maximum Likelihood in On-line Density Estimation*, Section 5.5, p. 472 (2011)](https://proceedings.mlr.press/v19/kotlowski11a/kotlowski11a.pdf#page=16), Wojciech Kotłowski and Peter Grünwald ask whether worst-case regret of order `(k/2) log n + O(1)` is possible for a regular minimal exponential family on its full natural parameter space if the strategy's first finitely many prediction losses are omitted.

## Result and scope

A regular minimal two-dimensional exponential family on its full open parameter domain has a unique internal MLE for every finite sample but infinite minimax conditional regret after every finite prefix and at every positive remaining horizon.

The example has base density proportional to $e^{-\|x\|}(1+\|x\|)^{-3/2}$ on the plane. Its natural parameter set is the open unit disk. The proof bounds the log partition function near the boundary and uses a tilted likelihood lower bound to show that the conditional Shtarkov integral is infinite. The obstruction applies to every prediction strategy, even with advance knowledge of the horizon.

The 2009 question of Grünwald and Harremoës concerning planar finite redundancy and infinite regret follows by marginalization from their earlier three-dimensional example. The note includes this deduction and an explicit related closed-domain model with exponent $7/4$; neither is counted as a separate new historical solution. The separate 2011 question about equality of SNML and Jeffreys prediction is not addressed.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the exact original question, the complete proof and the related work. The review identified the direct marginal consequence of the earlier Grünwald–Harremoës example and limited the historical claim accordingly.
