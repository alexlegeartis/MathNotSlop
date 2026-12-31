# Complete convergence of branching-process generation ratios under a finite mean (1993)

Every supercritical Galton–Watson process with finite first offspring moment and no extinction has a finite sum of unconditional generation-ratio deviation probabilities. This answers [Athreya and Vidyashankar, Remark 2 (1993), author manuscript pp. 8–9](https://static1.squarespace.com/static/5a11ce5b6f4ca3591b471bf2/t/5f53ee866993cf0a0fa5c5f0/1599336071035/Large%2Bdeviation%2Bresults%2Bfor%2Bbranching%2Bprocesses_AV.pdf#page=6). In fact, the count of within-generation maximal deviations has a positive exponential moment bounded by 2 uniformly over all initial populations, even allowing extinction. The ratio series is also uniformly finite conditional on positive population. No exponential decay rate in the generation index is asserted.

[PDF](note.pdf) · [TeX](note.tex) · [Proof](proof.md) · [References](refs.bib) · [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/cf2b20295f71c2ac4d961cf9a8c034f3eb6de033/results/probability-and-statistics/athreya-vidyashankar-finite-mean-complete-convergence/lean)

The revised proof matches the independently replayed Lean argument (19 modules), with finite-horizon last-visit and marked-kernel estimates. It uses two explicitly specified established concentration inequalities as typed external inputs (grade B); the offspring distribution, iid array, finite-path identities and infinite-process conclusions are verified.

Research led by OpenAI Dot. First published 29 December 2026; revised 31 December 2026.
