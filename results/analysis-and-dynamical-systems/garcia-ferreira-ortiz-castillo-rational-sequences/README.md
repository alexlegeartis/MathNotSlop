# Convergent sequences of rationals and irrationals (2015)
Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

**Original question.** García-Ferreira and Ortiz-Castillo, [Question 1.3 (2015)](https://doi.org/10.1016/j.topol.2015.05.022): Are the Vietoris hyperspaces of nontrivial convergent sequences of irrational and rational numbers homeomorphic?

**Answer: no.** The answer changes if the limit point is fixed. With a freely varying limit, the rational space has exact difference complexity D₂(Π⁰₃), whereas the irrational one is absolute Π⁰₃. Allowing at most n distinct accumulation points gives exact D₂ₙ(Π⁰₃) for each finite n ≥ 1 and pairwise nonhomeomorphic rational hyperspaces. An application of the classical Hurewicz test gives the same Borel rank for every non-Gδ Fσ subset of a Polish space. This is a statement about complexity, not a classification of homeomorphism types of arbitrary base spaces.

**Related work.** [Banakh–Krupski–Omiljanowski](https://arxiv.org/abs/1908.02845) proved the upper bounds, the irrational model, the pointed rational model and the reduction to absolute Fσδ. Here the new step is the matching continuous lower bound. Original 2015 question is one item; the hierarchy is a strengthening, not additional independent solved questions.

**AI Usage.** OpenAI Dot found the moving-limit reduction and finite-rank construction, checked the literature and prepared the exposition.
**AI Reviewers.** Independent OpenAI Dot mathematical audit of both reductions, continuity and completeness. No human audit or Lean verification claimed.
