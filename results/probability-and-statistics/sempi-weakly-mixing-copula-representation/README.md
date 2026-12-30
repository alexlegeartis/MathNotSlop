# Every copula admits a weakly mixing representation (2006)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Carlo Sempi's Problem 6.4 in Erich Peter Klement and Radko Mesiar, [*Open problems posed at the eighth international conference on fuzzy set theory and applications*](https://www.kybernetika.cz/content/2006/2/225/paper.pdf#page=5), Kybernetika 42(2) (2006), p. 229, asks whether admitting a representation by ergodic or weakly mixing transformations imposes particular properties on a copula.

## Result and scope

Every $n$-copula can be represented as the joint distribution of $n$ individually weakly mixing Lebesgue-preserving transformations of the unit interval. More precisely, for a prescribed joint distribution with uniform marginals, the tuples whose coordinates are weakly mixing form a dense $G_\delta$ subset of its representation space in convergence in measure. The proof uses a mixing Markov shift and a conditional coupling to preserve the entire prescribed joint law while perturbing one coordinate to a mixing endomorphism. This answers Sempi's 2006 question: requiring ergodicity or weak mixing places no further restriction on the copula.

The result concerns the entire prescribed static joint law on one common interval and individual weak mixing of each coordinate endomorphism. It does not require invertibility or commuting maps and does not claim simultaneous strong mixing or invariance of the copula under the product dynamics.

- [Full proof](proof.md)
- [PDF note](note.pdf)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact source question and the related literature within the stated scope. No formalization or human review is claimed.
