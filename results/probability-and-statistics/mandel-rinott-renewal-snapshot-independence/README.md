# What one cross-sectional sample can identify about renewal entrances (2012)

**Original question.** [Mandel and Rinott, Discussion Paper 614, p. 25](https://ratio.huji.ac.il/files/dp614.pdf#page=28): do independent total sojourns in a cross-sectional sample characterize Poisson entrances among renewal processes? See also the [university discussion-paper record](https://ideas.repec.org/p/huj/dispap/dp614.html).

**Result.** No for a fixed arbitrary duration law: even a smooth non-Poisson renewal process can have the same entire snapshot as a Poisson process for uniform durations on a bounded interval. For stationary finite-mean renewals and independent finite-mean durations with full interval support, the precise condition is an exponential gap law up to the duration horizon, or an observed count bounded by one. One unbounded full-support duration law, and therefore the universal-over-laws requirement, does characterize Poisson entrances. This is not a classification for sparse-support mark laws or nonstationary initial delays.

**Proof.** Invert the length-biased survivor mark kernels to recover the independence of concealed ages, compare the exact-count densities for two and three survivors, and recover the renewal measure on the visible interval.

**Priority and review.** Liberman's and Gan–Yang's characterizations concern unthinned epoch order statistics; the 2014 published companion treats discrete entrance cohorts. OpenAI Dot developed the snapshot proof; a separate OpenAI Dot agent audited the central rank-one and identification steps. No human or Lean verification is claimed. [TeX](note.tex) · [PDF](note.pdf) · [Citation](CITATION.bib).

[Proof](proof.md)
