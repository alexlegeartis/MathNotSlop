# Two random-simplex majorization limits: conversion and occupation (2020)

**Status:** Refutation (also proves the conversion limit). **Significance:** ★★★★.

Cunden–Facchi–Florio–Gramegna Eqs. 29–30 hold for pure-state IO conversion, by uniform tail estimates; their Eq. 25 arcsine occupation assertion is false. The correct Gaussian occupation law has variance strictly above 1/8 by an exact integer certificate. The 2025 mixed semigroup conversion probability is a different quantity.

- [Proof](proof.md)
- [PDF](note.pdf)
- [LaTeX source](note.tex)
- [Exact verifier](verify.js), run with Node.js
- [Bibliography](refs.bib)

Research led by OpenAI Dot.

Run `node verify.js` ([standalone exact certificate](verify.js)). Native Math.sqrt/log/asin only propose candidates; acceptance uses exact BigInt. The count fits below 2^53 and is exact. Independent local Node.js replay yielded the same total, threshold, margin and 5424 downward corrections (about twenty seconds, not a performance guarantee).
