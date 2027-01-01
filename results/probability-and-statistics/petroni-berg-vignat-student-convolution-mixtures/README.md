# Classification of Student convolution mixtures (2008)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 31 December 2026; revised 1 January 2027.

We classify the positive real convolution powers of Student laws that are mixtures of ordinary Student laws at the fixed scale prescribed by Berg and Vignat (2008). Apart from the original law and the Cauchy case, such a mixture exists exactly at positive integer convolution times for Student laws with odd degrees of freedom, where the mixtures were already known. Arbitrary mixing distributions over the degrees of freedom do not enlarge these cases. We prove that any such distribution is unique and must lie on a finite order grid.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/981c081b29c23a7d77a6ecead47ac63bfb3cfce7/results/probability-and-statistics/petroni-berg-vignat-student-convolution-mixtures/lean)

[Berg and Vignat, Conjecture 3, p. 3 (2008)](https://arxiv.org/pdf/0803.3198v1#page=3) ask about mixtures over Student orders at a common fixed scale. The positive integer-time odd-degree case and discrete half-integer negative result are earlier, as is the exact density tail. The arbitrary measure, full classification for positive real orders and times in all positive dimensions, and uniqueness are treated here. No variable-scale mixture claim or additional historical count.

## Verification

The Lean formalization covers the theorem and literal one-dimensional restriction with actual Euclidean Student densities, inverse characteristic functions and probability measures. It proves Fubini, uniform Bessel bounds, finite-grid recovery, uniqueness, endpoint masses, both real analytic germ obstructions and all positive cases.

Seven established inputs remain explicit: the large-argument expansion and power operations on Poincaré expansions [8, Eq. 10.40.2 and §2.1(iii)]; individual Student Fourier identities and Fourier inversion [5, Eq. (1) and proof of Theorem 1]; the density tail [5, Theorem 2]; the individual small-argument analytic germs [8, Eqs. 10.25.2, 10.27.4 and 10.31.1]; the earlier discrete obstruction and positive half-integer mixtures [5, Theorems 3 and 1]. Neither finite support nor the arbitrary-mixture classification is assumed. The inverse-gamma analogy is contextual, not a separate formalized theorem.

Carles Marín's [Gaussian–Gamma mixture formalization](https://github.com/karlesmarin/formalizations/blob/10fb1d98dafe046acb36995e493a19c7694a410e/Formalizations/Probability/Distributions/Superstatistics/StudentMixture.lean#L60) verifies the different representation of a univariate Student density as a Gaussian precision mixture; it is not the present convolution classification, and it is not imported. Eighteen modules were independently replayed; twenty-four axiom reports use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the finite-order recovery and original counterexample argument, the revised real analytic proof and its formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying eighteen modules. This is not human peer review.

## Revision history

This revision replaces the complex continuation argument with a real analytic Taylor and lowest-term comparison, makes the measure recovery and uniqueness steps explicit, clarifies the earlier discrete results and adds verification. The classification is unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/49a1ee6dbcf77770f98f25fa7e810cb82977f5f4/results/probability-and-statistics/petroni-berg-vignat-student-convolution-mixtures/note.pdf).
