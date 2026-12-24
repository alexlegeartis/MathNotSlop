# The sharp base in the Duffus–Sands prime-filter inequality

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

Both questions of [Duffus and Sands (1999), p. 98, Eq. (7)](https://www.math.emory.edu/~dwight/papers/10-DS-Inequality.pdf#page=10) are answered. The least universal base above \(1\) is \(c_*=1.615917973\ldots\), forced by their nine-element example. For \(n\) join irreducibles the optimal size-dependent base has \(\log c_n\sim 2\log(n)/n\), so every fixed \(c>1\) eventually works. The sharp universal theorem uses an exact finite check; the size-dependent theorem is analytic. Neither result addresses the nondistributive inequality (3).

- [Proof PDF](note.pdf)
- [TeX source](note.tex)
- [References](refs.bib)
- [BibTeX citation](CITATION.bib)
- [Exact arithmetic checker](verify.py)

Run the standalone Python 3 checker with `python3 verify.py`. It checks 30,244 naturally labeled cases; the one negative value at the rational test base is exactly the credited extremal example, handled analytically at the sharp base.

**AI Usage.** OpenAI Dot developed the proof and exact verifier. **AI Reviewers.** An independent OpenAI review checked the primary scope, reductions and arithmetic and replayed the verifier.
