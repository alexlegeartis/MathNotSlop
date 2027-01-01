# Borsuk covers for unitary-invariant sets in eight dimensions (1933)

Note 28. Restricted result for the 1933 Borsuk partition question, not a resolution in all of \(\mathbb R^8\). Every bounded positive-diameter unitary-conjugation-invariant subset of traceless Hermitian \(3\times3\) matrices has a smaller-diameter partition into at most nine pieces. The complex projector plane \(X\) has a unique diametrical completion \(K\), with \(b(K)=9\) and a nine-piece compact cover of squared diameter at most \(2-1/3200\). Every superset in this space of the whole \(X\) of squared diameter at most \(2+1/10000\) has a nine-piece smaller-diameter partition.

The known \(b(X)=9\), qualitative caps, and single-spectrum orbit results are credited to the preceding work of [acprk, R23](https://github.com/acprk/openai-math-remarks/blob/ec0efe368bb0dd10b36ffbf4a997e4faf823d4f1/remarks/R23-cp2-borsuk-nine/note.tex), [Myeongjin Kang](https://doi.org/10.5281/zenodo.23432031), and [Alex Chengyu Li](https://doi.org/10.5281/zenodo.24791487). Li's [prior Lean](https://github.com/crabsatellite/borsuk-number-complex-projective-plane/blob/df10a69de73d6096cea0226d450c7e512f9bdcf4/BorsukCP2Main.lean#L77) is not imported or replayed. The present arguments concern arbitrary unions of complete orbits rather than just individual fixed spectra, and the particular completion and near-extension assertions.

- [PDF](note.pdf)
- [Proof](solution.md)
- [Bibliography](refs.bib)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/geometry/borsuk-unitary-invariant-eight/note.pdf)
- [Original question, p. 190](https://matwbn.icm.edu.pl/ksiazki/fm/fm20/fm20117.pdf#page=8)
- [Lean verification and reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/78bad7f45631456caa5da2db9a7271366550d377/results/geometry/borsuk-unitary-invariant-eight/lean)

First published 6 December 2026; revised 1 January 2027. Grade B, the complete checked principal mathematical scope depends on the explicit classical Hermitian spectral and basis-extension results plus the two earlier R23 assertions for the stated quantitative/exact lower bounds. The qualitative analytic nine-cap existence is unconditional. No new historical solution count.
