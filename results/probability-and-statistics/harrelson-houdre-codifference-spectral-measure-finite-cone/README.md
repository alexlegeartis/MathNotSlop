# Codifference spectral measures of finitely dependent infinitely divisible sequences (2003)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 29 December 2026; revised 1 January 2027.

We prove that a finite positive measure on the circle occurs as the codifference spectral measure of an $m$-dependent stationary real infinitely divisible sequence if and only if it has a density that is a nonnegative sum of at most $2m+1$ squared moduli of specified polynomials of degree at most $m$. This answers a question of Harrelson and Houdré (2003), gives a finite algebraic feasibility criterion, and yields a realization by a Gaussian and finite compound Poisson generator. For $m\ge2$ an explicit nonnegative trigonometric polynomial of degree two cannot occur.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/ad14e4d0af65e5e82ee8e3ed3b7edc63a1633cb7/results/probability-and-statistics/harrelson-houdre-codifference-spectral-measure-finite-cone/lean)

[Harrelson and Houdré (2003), §4 p. 880](https://projecteuclid.org/journals/annals-of-probability/volume-31/issue-2/A-characterization-of-boldsymbolm-dependent-stationary-infinitely-divisible-sequences-with/10.1214/aop/1048516538.pdf#page=32); see also [the manuscript dated 1 March 2001, p. 28](https://houdre.math.gatech.edu/research/papers/id_mdeps.pdf#page=28). The theorem includes both the source's ordered-block dependence and the stronger independence of pairwise-separated finite index sets. The earlier moving-average representation and codifference identities are used; compact normalized rays and finite compression supply the finite cone. The finite polynomial feasibility reduction decides the algebraic moment data after the Fourier tail condition has been established, with no executable quantifier elimination or black-box tail test claimed.

## Verification

The Lean formalization verifies the theorem for actual probability laws on real sequences, including the source's ordered-block condition and the stronger separation condition. It checks all Fourier identities, finite compression, realization, the obstruction and the finite polynomial reduction. Seven established inputs remain explicit: the moving-average representation [4, Theorem 2.1], the normalized exponent, Lévy--Khintchine formula and finite Gaussian/Poisson realization [6, Theorem 8.1], [7, Theorem 1.2], Fourier uniqueness [2, p. 459], real Fejér--Riesz factorization [3, Theorem 4], and the correctness interface for a real-field decision procedure [1, Theorem 2.27 in arXiv v1]. The formal reduction does not implement quantifier elimination or prove its effectiveness. Separate prior Lean developments cover the [multivariate Lévy--Khintchine formula](https://github.com/google-deepmind/formal-papers-2026/blob/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2602.10926/Papers/arxiv_2602_10926/ConstCoeffLevyKhintchine.lean#L723) with Euclidean truncation (including the normalized log at line 802), and [Fejér--Riesz factorization](https://github.com/google-deepmind/formal-papers-2022/blob/3945eb921d3385b07ded8c4eca6bd2645f624f10/arxiv/2206.02826/Papers/arxiv_2206_02826/FejerRiesz.lean#L399) with a real-coefficient clause. These are ingredient results; the adapters to our coordinate and Fourier conventions are not imported here. Twenty-eight modules were independently replayed and the twenty-four main axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the finite-cone characterization, the finite decision reduction and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying twenty-eight modules. This is not human peer review.

## Revision history

The closed normalized chart replaces the earlier limiting argument. We make the ordered-block source hypothesis explicit, use real Fejér--Riesz factorization for the even class, and give the exact polynomial feasibility reduction and its limits. The finite-cone characterization is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2d736814ebe5bf53bc05a548b8a93b30bb133edf/results/probability-and-statistics/harrelson-houdre-codifference-spectral-measure-finite-cone/note.pdf).
