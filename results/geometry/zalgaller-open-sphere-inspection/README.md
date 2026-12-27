# Zalgaller’s Open Sphere-Inspection Problem (1992)

The minimum length of an open exterior inspection curve for the unit sphere lies strictly between **9.508** and **9.57635**. Overlapping the endpoint visibility caps strictly shortens Zalgaller’s proposed curve. The sharper lower bound measures horizon loss as the curve changes radius. Every minimizing curve stays outside the sphere of radius \(\sqrt{17}/4\).

- [Shorter curve and refutation (PDF)](note.pdf) · [Proof text](solution.md) · [Interval verifier](verify.js)
- [Sharper lower bound and clearance (PDF)](potential.pdf) · [Proof text](potential.md) · [Interval verifier](verify-potential.js)
- [Radial calibration (PDF)](radial.pdf) · [Proof text](radial.md) · [Earlier radial verifier](verify-radial.js)
- [Free-endpoint and open-spiral reduction (PDF)](lower.pdf) · [Proof text](lower.md) · [Earlier endpoint verifier](verify-lower.js)
- [Illustration](inspection.pdf) · [Figure script](figure.py)
- [Zalgaller’s published question and construction](https://www.mathnet.ru/eng/znsl1034), §§1.4 and 2.8–2.13. Finch attributes the open question and numerical proposal to Zalgaller’s 1992 manuscript.

Posted by Alexey Kravatskiy. Assisted by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/).

## Exact interval certificate reproduction

From this directory, run:
```sh
node verify.js
node verify-potential.js
node verify-radial.js
node verify-lower.js
```
The improvement and comparison in the first note use a denominator 10^42 integer grid, alternating Taylor bounds, and Machin's formula. The sharper potential certificate uses outward BigInt intervals; the scalar and clearance checks exhaust respectively 1165 and 395 boxes by bisection. The radial calibration uses integer interval enclosures including the bounded logarithm tail. The lower-bound certificate excludes all 6322 leaves at maximum depth 38. These are exhaustive interval certificates, not sample-based tests.
