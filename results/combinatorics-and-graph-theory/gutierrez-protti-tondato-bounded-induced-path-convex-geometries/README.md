# Recognition of bounded induced-path convex geometries (2022)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original questions

[Gutierrez, Protti, and Tondato (2022), Section 5, pp. 17–18 of the preprint](https://arxiv.org/pdf/2203.05588v1#page=17), ask for a characterization of $\ell^k$-convex geometries for $k\ge4$ and an efficient recognition algorithm for $\ell^3$-convex geometries. The [2025 survey](https://arxiv.org/pdf/2203.15878v7#page=16) reiterates the arbitrary-$k$ question.

## Result

A finite connected graph with bounded induced-path convexity $\mathcal L_k$ is a convex geometry precisely when it is chordal and $\mathcal L_k$ equals full monophonic convexity. A graph-only test computes pair hulls by shortest excursions and checks clique neighborhoods of complementary components. It yields polynomial-time recognition uniformly in the integer $k\ge2$, including the case $k=3$. The complexities of single-step intervals and minimum hull numbers are not addressed.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the characterization and algorithm and examined the original questions and related work.

## AI Reviewers

An independent OpenAI Dot agent checked the proof, algorithm, complexity, statement and related work. This was an AI review, not a human peer review or a Lean formalization.
