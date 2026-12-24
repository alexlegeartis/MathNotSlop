# The Exterior of a Permutation: Its Exact Table and Limiting Law

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

From [Elizalde–McNamara (2015), §6](https://arxiv.org/pdf/1508.05963v1) ([v2](https://arxiv.org/pdf/1508.05963v2), [journal](https://doi.org/10.1093/imrn/rnw293)). Problems 6.3, 6.6 and 6.7 receive an exact all-column table recurrence, limiting mean and limiting distribution. Two separate congruence suggestions in §6.1 and §6.3 fail first at n=12. The limiting mean lies strictly between 1.91268947785 and 1.91268947787.

The all-column method extends Bóna’s shortest-bifix first-column argument; Pan–Remmel’s first-column formula is also prior. The explicit convergent series gives certified values for the limit; no elementary closed form is claimed. Problem 6.8, the full no-carrier enumeration, is not addressed.

- [Proof source](note.tex) · [Source references](refs.bib) · [Citation](CITATION.bib)
- Run `node verify.js` to replay the exact BigInt table through n=14, independent tests through n=8, the exact mean interval, and both congruence failures. Uses no dependencies.
- Independent AI review checked the mathematics, the source scope, and the exact checker.

**AI Usage.** OpenAI Dot developed the proof, literature screen, and exact checker. **AI Reviewers.** Independent AI review verified the mathematics, source scope, and exact checker.
