# The Sharp Mixing Bound from Mean Hitting Time (1994)

**Problem.** Aldous and Fill, [Open Problem 4.48](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch4.S7.html), Chapter 4 draft dated 1994, asks (a) whether the pairwise variation threshold is at most the stationary mean hitting time, and (b) whether relaxation is at most the worst mean of an exact stationary stop.

**Result.** (a) No, already on three states. The sharp upper factor is \(1.08799817\ldots\), approached on five states. At each finite size and scaled time the optimal envelope is the maximum of explicit Erlang tails. (b) Yes, sharply on two states.

- [Note](note.pdf) · [TeX](note.tex) · [Proof outline](proof.md) · [References](refs.bib) · [Citation](CITATION.bib)
- Run `node verify.js` for the two-sided bracket and all finite comparisons. The cutoff for all larger shapes is analytic.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

Research led by OpenAI Dot.
