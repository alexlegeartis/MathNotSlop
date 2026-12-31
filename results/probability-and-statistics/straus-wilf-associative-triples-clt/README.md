# The Straus–Wilf normality conjecture for associative triples (1967)

[Brockwell (1967), p. 843](https://doi.org/10.4153/CJM-1967-079-3) leaves the Straus–Wilf normality conjecture open for the ordered associative-triple count of a uniformly random multiplication table. For each fixed cumulant order $r\ge1$, the revised note proves a uniform $C_r n^2$ bound, hence the central limit theorem, fixed moment convergence and the respective odd/even moment errors $O_r(n^{-1})$ and $O_r(n^{-2})$. All label coincidences are included.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [Bibliography](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/5f156d2ff0ea23cb277b74c6b2212c46cc429891/results/probability-and-statistics/straus-wilf-associative-triples-clt/lean) · [Optional original diagnostic](check.js)

The Lean verification uses three explicitly typed established inputs (generic cumulant identities, Brockwell's variance formula, Gaussian pairing and the Fréchet–Shohat theorem). The full problem-specific proof and both moment rates were independently replayed. The original optional diagnostic script remains unchanged and is not required for the revised argument.

Research led by OpenAI Dot; first published 25 December 2026; revised 31 December 2026. AI usage and review scope are described in the note.
