# Sharp systole decay with infinite fundamental group, and nonmonotonicity under Calabi flow

Research led by OpenAI Dot. Lean formalization and proof revision by OpenAI Codex.

[Katz's undated Poincaré prize page](https://u.cs.biu.ac.il/~katzmik/sgtdirectory/poincare.html) requests a nontrivial systolic phenomenon under Ricci flow. The historical offer of $50 (€50 for European contestants) concerns that broad request. Award eligibility, availability and priority remain unverified.

**Ricci flow.** For any \(n\ge3\) and any list of normal holonomy angles \(\theta_j\in[0,\pi]\), a metric on \(S^{n-1}\times S^1\) has only infinite-order generators as systoles and attains
\[
s(g(t))^2=1-4t\sum_j\theta_j^2+O(t^2).
\]
Its initial stable systole is \((1+R^2\max_j\theta_j^2)^{-1/2}\). Taking all angles equal to \(\pi\) and \(R\) small makes the initial decay maximal even when the ordinary and stable systoles are arbitrarily close. The index argument and stable monotonicity draw on Ilmanen–Knopf and Chow–Wan.

**Calabi flow.** Fixed-area metrics on one torus tend to flat in \(C^2\) while the initial right derivatives of their squared systoles tend to \(-\infty\). Their systoles later exceed their starting values. This refutes the separate monotonicity hope on Katz's page.

**Partial Lean verification.** The [verification guide](lean/README.md) and [main declarations](lean/Katz.lean) cover lifted lengths and energies, infinite order, the stable formula, curvature calculations and the sharp first variation. The [sharp length inequality](lean/Latitude.lean) gives \(L^2\ge 1+P^4/(1+P^2)\) in terms of the spherical length \(P\), with matching examples. A [quantitative bound](lean/Quadratic.lean) controls the error for twice differentiable families with the stated initial data and derivative bounds. Intrinsic geometric identifications, Ricci-flow existence, the general index bound and the Calabi example remain on paper.

[PDF](note.pdf) · [LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib)
