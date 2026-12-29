# Uniform Bicaterpillars and the Group-Elimination Property (1996)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

David Aldous, *Probability Distributions on Cladograms*, in *Random Discrete Structures*, IMA Volumes in Mathematics and its Applications 76, Springer, pp. 1–18, 1996, [doi:10.1007/978-1-4612-0719-1_1](https://doi.org/10.1007/978-1-4612-0719-1_1). [Author manuscript §3, pp. 8–9, Conjecture 2](https://www.stat.berkeley.edu/~aldous/Papers/me69.pdf#page=9), dated August 22, 1996. The proceedings hardcover appeared in December 1995.

Are the Yule, uniform labeled cladogram and uniformly labeled comb models the only exchangeable families satisfying the group-elimination property? This property asks that, conditional on a prescribed set of leaves forming a clade, deleting the entire clade gives the usual law on the complementary leaves. The conjecture is repeated by [Zhu, Degnan and Steel (2011), §7, p. 226](https://doi.org/10.1016/j.tpb.2011.03.002).

## Result and scope

Uniform labeled bicaterpillars form a fourth such family. The construction splits a uniform permutation at a distinguished additional marker, making a comb on each side. A prescribed proper clade of size $b\ge2$ must occupy one of the extreme length-$b$ blocks; conditioning on either block leaves the remaining permutation uniform. This proves the original external group-elimination identity for all $n$ and admissible group sizes, with clade probability $2/\binom{n+1}{b}$.

The family differs from Yule and comb by its four-leaf balanced probability, and from the uniform cladogram law by a five-leaf example. The bicaterpillar shape class and general exchangeable hierarchy representations were known. The contribution is the conditional deletion identity and the resulting counterexample, not a classification of all such laws, a claim of first use of bicaterpillars, a conditional law inside the eliminated clade, or a Markov branching result.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
