# Lucas trace sequences as simultaneous orderings (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Jean-Luc Chabert, [*An overview of some recent developments on integer-valued polynomials: Answers and Questions*](https://doi.org/10.5802/acirm.27), *Actes des rencontres du CIRM* 2(2) (2010), 3–14, [Question E, p. 12](https://www.numdam.org/item/10.5802/acirm.27.pdf#page=11), asks:

> Find natural subsets of $\mathbb Z$ which admit simultaneous orderings, that is, sequences which are $p$-orderings for every prime $p$.

Cahen, Fontana, Frisch and Glaz, [*Open Problems in Commutative Ring Theory* (2014)](https://doi.org/10.1007/978-1-4939-0925-4_20), [Problem 16, manuscript p. 8](https://www2.math.uconn.edu/~glaz/My_Articles/OpenProblemsInCommutativeRingTheory.Springer14.pdf#page=8), formulate the more specific question:

> Are there any other ‘natural’ self ordered sequences neither obtained by a dynamical construction nor by an affine map applied to the three previous examples?

The dynamical construction refers to iteration of a polynomial on the integers. The three examples are the usual alternating enumeration of the integers, the squares and the triangular numbers. Geometric sequences are already covered by polynomial iteration. The word “natural” is explicitly informal. Chabert's [2014 survey, Section 5.2, Question 2](https://www.lamfa.u-picardie.fr/chabert/graz.survey.pdf#page=12) and Cahen–Chabert [2016, p. 325 after Proposition 25](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Cahen-Chabert.pdf#page=16) repeat the question.

## Result and scope

For every integer $s$ with $|s|\geq3$, the Lucas trace recurrence $a_0=2,\ a_1=s,\ a_{n+2}=s a_{n+1}-a_n$ is a simultaneous ordering of its value set for all primes. A cyclotomic factorization and inversion invariance give the integrality of its Newton interpolation quotient. For $s\geq3$, the sequence is neither an affine image of the classical examples nor a unary rational polynomial orbit. In particular, the even-index Lucas numbers answer Chabert's question about additional natural simultaneous orderings.

One historical natural-example question, including its 2014 and 2016 reprises. No classification of all second-order recurrences is claimed. Earlier classical examples and the Codex Calculemus 2026 study of the arithmetic and geometric cases are credited in the proof.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the original question and the related literature within the stated scope.
