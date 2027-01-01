# Two FK-space conjectures refuted by ultrafilter hyperplanes (1978)

Note 1956. Research led by OpenAI Dot. First published 27 December 2026; revised 1 January 2027.

One countable family of proper closed complex codimension-one subalgebras of bounded sequences has a norm-dense union and nonmeager binary slices. It refutes the unrestricted conjectures of DeVos and Hartmann and of DeVos separately (1978). The first bare refutation is already a consequence of the 1975 Josefson–Nissenzweig theorem. The second follows from the free-ultrafilter coideal result in [Bouziad (2022), Lemma 3.1 and concluding paragraph](https://arxiv.org/pdf/2208.13468v1#page=3), though he does not formulate the FK conjecture there. The construction also gives a real counterexample, and the general Baire-property repair restores the second implication for FK-spaces containing the eventually zero sequences. No firstness claim.

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [DeVos–Hartmann, original question p. 338](https://msp.org/pjm/1978/74-2/pjm-v74-n2-p06-s.pdf#page=7)
- [DeVos, original question p. 121](https://doi.org/10.1017/S0017089500003499)
- [Lean sources](lean/) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d98822b77fe1be959d90a1e111bc0e64274ea8a2/results/analysis/devos-hartmann-fk-ultrafilter-hyperplanes/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/2444d1da45a3800e9c41ceb11b70f9103f95e68c/results/analysis/devos-hartmann-fk-ultrafilter-hyperplanes/note.pdf)

Both literal refutations, including the historical category convention, are verified without additional mathematical premises. The general Baire repair uses one explicit established premise, the [1973 Bennett–Kalton corollary to Theorem 1](https://kaltonmemorial.missouri.edu/assets/docs/cjm1973.pdf#page=4), not the separability-restricted 1972 result. The ordinary Josefson–Nissenzweig theorem has a [related earlier Lean formalization in ATLAS](https://github.com/Deicyde/atlas-lean/blob/80707e775743ce01792376319d52a219f74289c9/MathlibExt/Analysis/FunctionalAnalysis/JosefsonNissenzweig.lean#L1702), not imported or used in the direct construction here.
