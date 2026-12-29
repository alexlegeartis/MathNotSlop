# Polynomial evaluation of the rational-subsemigroup kernel idempotent

Alexey Kravatskiy

Research led by OpenAI Dot

For every nonempty rational subsemigroup of a finitely generated free semigroup, the specific profinite idempotent constructed by Costa and Steinberg can be evaluated in a finite semigroup in polynomial time jointly in an automaton for the rational language and the explicit multiplication table. A product-automaton search skips precisely the words for which the current idempotent is unchanged.

## Original question

[Costa–Steinberg (2009), arXiv:0908.0439v1, §7, p. 28](https://arxiv.org/pdf/0908.0439v1#page=28); [institutional preprint, p. 33](https://www.mat.uc.pt/preprints/ps/p0928.pdf#page=33); [journal paper (2011)](https://doi.org/10.1112/plms/pdq024).

The historical question is the polynomial-time extension of the prescribed Reilly–Zhang idempotent evaluation from the entire free semigroup to arbitrary rational subsemigroups. The staircase algorithm for the former is due to [Almeida–Volkov (2003), §4, Lemma 4.2, Proposition 4.3, Lemma 4.4 and Theorem 4.5](https://doi.org/10.1142/S0219498803000519). The present proof gives the general extension, without claiming their staircase mechanism as new. The fixed-alphabet bound and sofic-shift consequence are not separate historical answers.

[Proof](proof.md) · [PDF](note.pdf) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the direct image-based successor search and polynomial complexity proof and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the proof, original question, exposition and relevant prior literature on 29 December 2026.
