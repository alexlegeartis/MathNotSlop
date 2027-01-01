# Sharp Bernstein exponents for ratios of gamma functions (2019)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

For $x,h,a>0$, we classify when $(\Gamma(x+h)/\Gamma(x))^a$ is a Bernstein or a complete Bernstein function: $a\le\min(1,1/h)$ and $a\le1/\lceil h\rceil$, respectively. The latter sufficiency follows also from earlier Lévy exponents. Thus the divided gamma power of Qi and Agarwal (2019) is Bernstein exactly for gaps of magnitude at least one. We also classify complete monotonicity for the two functions posed by Qi, Guo and Chen (2006), correcting Chen, Mansour and Zou (2012).

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/01d8bcb87faa0b17d3c56bc9e37c56fa64171fe5/results/analysis/qi-agarwal-gamma-ratio-bernstein/lean)

[Qi and Agarwal, 2019, §2.1, p.5](https://d-nb.info/1180358589/34#page=5) ask about the divided gamma power including the diagonal. Earlier convexity already excludes small positive nonzero gaps, as their discussion notes, and its nonaffine pointwise limit excludes the diagonal; the positive CBF range also follows from earlier gamma-ratio exponents [Kyprianou–Rivero (2008), Example 2, (20)](https://doi.org/10.1214/EJP.v13-567), [Caballero–Pardo–Pérez (2010), Theorem 3.1](https://www.math.uni.wroc.pl/~pms/files/30.1/Article/30.1.1.pdf) and [Kyprianou–Pardo–Watson (2014), (15)](https://doi.org/10.1214/12-AOP790). The sharp necessity and additional ordinary Bernstein range are the central result. [Qi, Guo and Chen, Open Problem 2, p.434](https://files.ele-math.com/articles/mia-09-41.pdf#page=8) is the linked 2006 complete monotonicity question, including the unit-gap case. The earlier negative result for Q outside unit gap is credited, not counted anew.

## Verification

The Lean formalization covers both theorems in full, including the diagonal and translation, with actual Gamma, real powers, smooth all-order derivative signs and holomorphic Pick extensions. Its five explicit established inputs are log-convexity [11, Lemma 1], the holomorphic Gauss log-Gamma formula, Laplace and Laplace–Stieltjes calculus, class and representation theorems [13, Theorems 1.4, 3.2, 6.2 and Proposition 3.6(iii); 11, Proposition 1], and Gamma/digamma regularity, asymptotics, recurrence, integral and first-order bounds [1, §§5.2, 5.5, 5.8, 5.11; 11, Lemma 2; 5, Theorem 1]. The increasing defect and sharp phase ceiling are derived, not assumed. The [PaperLib formalization](https://github.com/google-deepmind/formal-papers/blob/8391c739c56881e15eedc60678b787bd7d558f9f/PaperLib/Analysis/CompletelyMonotone/GeometricMean.lean#L297), using Tau Ceti's Bernstein and Pick machinery, verifies related shifted powers, weighted geometric means and rescaling of CBFs, not this classification; it is not imported or replayed. Twelve modules were independently replayed and thirty-six axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the convolution and Pick arguments, revised proof and Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying twelve modules. This is not human peer review.

## Revision history

This revision replaces the integration-from-infinity argument by logarithmic complete monotonicity, uses the Stieltjes measure of the defect, and gives a finite Gauss telescope with an explicit boundary point. The original diagonal case is made explicit and prior credit and verification are added. The conclusions are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/qi-agarwal-gamma-ratio-bernstein/note.pdf).

