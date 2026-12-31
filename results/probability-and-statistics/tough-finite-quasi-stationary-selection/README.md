# Selection of quasi-stationary distributions by empirical resurrection (2021)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Oliver Tough (2021), p. 7](https://arxiv.org/pdf/2112.02941v1#page=7), reiterated in the [2022 publication, p. 6](https://doi.org/10.1214/22-ECP475), asks which quasi-stationary distributions, if any, are selected by ordinary empirical resurrection for reducible killed Markov processes. The note treats the full finite-state question.

## Result

For every finite killed Markov chain, the empirical occupation measure of its ordinary resurrection process converges almost surely. When the states reachable from the sampled initial state are transient, the support of the limiting measure is a polytope computed from the leading Jordan coefficient of the Green matrix. Unless this polytope is a point, the law is equivalent to relative Lebesgue measure on its interior. A contractive system of distributional equations determines the entire law. In particular, repeated Perron values and nontrivial Jordan blocks can lead either to deterministic nontrivial mixtures or to continuously distributed quasi-stationary distributions. This answers Tough's finite-state selection question.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the spectral and branching argument, the exact support and density proof, and the distributional characterization, and checked related literature.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the original question, the spectral and branching arguments, the support and distributional conclusions, and relevant prior work.
