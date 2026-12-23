# A single large jump refutes the random-walk hull perimeter conjecture (2018)

**Question:** [McRedmond and Wade, §1.5, Conjecture 1.13](https://arxiv.org/pdf/1803.08293#page=4), [published article](https://doi.org/10.1214/18-EJP257). Does Var(Lₙ)/log n have a finite positive limit for every finite-variance drift walk with zero longitudinal and nonzero transverse variance?

**Answer:** No. A transverse Pareto jump yields polynomial growth of the variance of the *full* convex-hull perimeter. More generally, if P(|ξ|>t) varies regularly with exponent −α for 2<α<3, the variance is asymptotic to Kα n³ P(|ξ|>n), with Kα the explicit single-jump integral in the note. Finite-third-moment and bounded cases are not counterexamples. The prior 2020 one-chain estimate and full-perimeter logarithmic upper bound are credited; no joint central limit theorem is asserted. Suggested significance ★4.

**AI Usage:** OpenAI Dot derived the counterexample and the asymptotic and prepared the note. **AI Reviewers:** An independent AI audit checked both the elementary disproof and the full truncation proof. No Lean or human certification is claimed.

[Proof](proof.md)
