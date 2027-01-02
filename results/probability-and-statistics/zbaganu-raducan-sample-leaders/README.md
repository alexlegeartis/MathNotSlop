# Sample leaders and joint extrema (2021–2022)

Note 946. Alexey Kravatskiy. Research led by OpenAI Dot. First published 23 December 2026; revised 2 January 2027.

For arbitrary joint probability laws, including atoms, we prove the law-uniform finite-sample bound
\[
 c_n\ge(1-1/n)a_nb_n-\frac{16n(n-1)}{(n-2)^3},\qquad n\ge3.
\]
Here the probabilities concern greatest and least observations (not merely maximal/minimal elements). Thus their lower limits satisfy \(c\ge ab\). This extends the restricted inequality in [Răducan–Zbăganu (2022), Theorem 1(iii), Remark 9](https://doi.org/10.3390/math10224199), and answers [Zbăganu's CAIM 2021 question, p.6](https://www.romai.ro/caim_conf/Caim21/web/file/zbaganu_caim_21.pdf#page=6). A bounded measurable-injective three-segment example for the follow-up §6 has ordinary limits \(a=b=1/2,\ c=1/3\), and hence strict inequality; it does not assert membership in their more restrictive smooth increasing-first-coordinate subclass.

For independent real coordinates, a positive lower limiting leader probability holds exactly when all but at most one marginal have an atom at the essential upper endpoint. The finite-vector-block product result allows an arbitrary scalar; [Răducan et al. (2022), Proposition 9(2)](https://doi.org/10.3390/math10101623) already proves the continuous-scalar case, Corollary 1 gives the ratio-dependent positive-integer bound, and Remark 1 gives the all-but-one finite-range case. Their Prop. 2(a) immediately refutes the literal two-infinite-support conjecture for bounded supports with endpoint atoms; our explicit example is an illustration, not a new historical refutation. Prop. 4 and Prop. 9(3) handle earlier special unbounded cases. The unrestricted no-top criterion establishes zero lower limit, not necessarily full convergence. The exact overlapping questions in [Note 708](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/raducan-sample-coordinatewise-extremes/proof.md) are counted once; its earlier law-dependent reciprocal-multiplicity argument is distinct from the present uniform bound. No firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/cd6c87bfedc6ef17ca04b6d02748bcd1eef85511/results/probability-and-statistics/zbaganu-raducan-sample-leaders/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/zbaganu-raducan-sample-leaders/note.pdf) · [First repository PDF](https://github.com/alexlegeartis/MathNotSlop/blob/6e1eea626e85c3be75d1680ad2b7e5262bcb8502/results/probability-and-statistics/zbaganu-raducan-sample-leaders/note.pdf)

**Grade A, modified route.** All twenty-two exact modules independently replayed; 202 named reports were standard-only (198) or axiom-free (4). Actual measurable partial orders, iid sample probabilities, mark projection, extremal-index moments, uniform bound/lower limit, actual uniform-interval injection and its three limits, independent product criterion and the explicit infinite-support example are covered without external mathematical premises. The known source results are credited as antecedents, not imported premises. A bounded metadata search found no exact prior Lean match; GitHub code search was inaccessible, not an exhaustive negative result. No formalization-priority claim.

**AI Usage:** OpenAI Dot developed the argument and its accompanying Lean formalization, including the revised measurable marking, symmetry and selection steps.

**AI Reviewers:** Separate OpenAI Dot review reconstructed the proof, checked source scope and priority, and replayed all twenty-two exact Lean modules. This is AI review.
