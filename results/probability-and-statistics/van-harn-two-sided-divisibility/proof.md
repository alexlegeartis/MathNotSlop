# Proof and provenance

## Original question

> Can the weak closures of the two-sided divisibility classes $\overline G_\lambda$ be characterized by a single functional equation? (Paraphrase, van Harn, 1978, p. 189.)


The complete mathematical proof appears in note.tex. Three core mechanisms distinguish the new characterization from merely restating the one-sided criterion:

1. The original completely monotone transform defect becomes a Bernstein-function test after taking its difference from the value at zero. In weak closure the two halves of the finite canonical Lévy measure can develop Gaussian atoms, but their contribution to the exponential test would grow faster than every linear function. This proves that positive-parameter limits cannot have Gaussian components.
2. For sufficiency use the bounded Bernstein functions B_n=B/(1+B/n), then log(1+B_n) to generate valid one-sided factors. Weak convergence of the weighted measures (1−e^(−x))η_n follows by integer Laplace moments on the compact coordinate e^(−x). Multiplication by a bounded continuous kernel then gives canonical spectral convergence, even when the limiting two-sided law has infinite variation.
3. At the infinite endpoint, the doubling inequality for each Bernstein function controls ∫(e^(−sx)−e^(−2sx))ν(dx) and forces finite variation. The explicit witness e^(−x)/[x(1−e^(−λ₀x))] has exact membership threshold λ₀ and lies in the weak closure but not the unclosed class.

Primary: https://ir.cwi.nl/pub/12969/12969D.pdf#page=194 . Independent visual review downloaded the CWI final monograph (206 pages), verified printed pp. 188–189 with Definition 5.7.2/Eq(5.7.2), p. 137 Lemma 5.1.4 and pp. 157–159 Theorems 5.4.5 and 5.4.8. The 1990 overlapping all-ID functional equation discussion is https://doi.org/10.2143/AST.20.1.2005483, p. 64 Remark (6).

Priority: live complete Left to Solve 89,182 solved rows, actual MathNotSlop catalogue e5c4806, zero exact source or relevant semantic hits. Targeted later author/title/class-definition searches found related one-sided work and classical canonical representations; no exact later two-sided weak-closure theorem located. No absolute novelty claim.

Independent root review passed all theorem arguments and the companion resolvent equivalence on 25 December 2026. One historical question and proof group. No separate count for Hürlimann or routine LK reformulation.

## Related Work

The original sources and previous results listed above are credited. Exact statement and mechanism searches through 2026, including the Left to Solve catalogue, did not identify a matching complete result within this scope. No absolute priority claim is made.


## AI Usage

Research led by OpenAI Dot, which developed the proof and exposition.

## AI Reviewers

Independent OpenAI Dot mathematical and source review passed on 25 December 2026. No human peer review or Lean formalization is claimed.

