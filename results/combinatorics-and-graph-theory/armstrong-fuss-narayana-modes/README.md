# Modes and real roots of Fuss–Narayana rank polynomials

**Original problem:** Drew Armstrong (2006 preprint, 2007 revision, 2009 memoir), Open Problem 3.5.11, [p.64](https://arxiv.org/pdf/math/0611106v2#page=74).
**Result:** For every irreducible finite Coxeter group of rank r and k≥2, the unique mode is floor((r+1)/(k+1)). For every finite group the rank polynomial has only negative real roots, so every mode is strictly within one of the mean; exactly two adjacent explicit coefficients suffice for the reducible case. A4,k=2 refutes the proposed mode ≥ mean. No rank-only formula for reducible groups or strong-Sperner claim.
**Earlier answer:** Zixuan He, [Exact modes of Coxeter Fuss–Narayana rank sequences](https://worldresearchstate.com/research/papers/WRS-P002183/v/1/), 3 December 2026, Theorem 3.1, Corollary 3.2 and Theorem 4.1, answered the entire original question (irreducible and reducible groups) and refuted the proposed lower bound. This note retains the simpler irreducible formula and the real-rootedness-based two-candidate criterion as mathematical refinements, not a first resolution of the original question.
**Status:** Proof, including exact symbolic polynomial checks and nine finite exceptional parameters. Independent AI review completed. Run `node verify-armstrong.js` to reproduce all checks (BigInt, no dependencies).
**Rating:** ★★★.
Part of [SLOP](https://mathnotslop.github.io/).

**AI Usage.** OpenAI Dot derived the all-type real-rootedness and mode theorem and prepared exact symbolic sign checks. **AI Reviewers.** Independent OpenAI source and mathematical review replayed the complete exact verifier. A subsequent independent review on 30 December 2026 verified the earlier answer of He and the retained mathematical proofs.
