# Removing the Even Factor of a Cyclic Spectral Pair (Fuglede, 1974)

## Fourth power on the smaller odd prime (16 December 2026)

Let $p>r$ be odd primes and let $a\ge1$, $b\ge0$. Projection from $C_{2^b}\times C_{p^a}\times C_{r^4}$ to the odd factors is injective on each member of an odd-cardinality spectral pair and preserves the **given** pair. Consequently odd-cardinality spectral sets in this group are exactly the translational tiles. The proof uses exact masses at the first two base-$r$ digits; the odd-group tiling implication is known by Malikiosis. This does not treat arbitrary exponents when the fourth power belongs to the larger prime.

- [Full proof (PDF)](arbitrary-fourth-smaller.pdf) · [LaTeX](arbitrary-fourth-smaller.tex)

## Arbitrary odd prime power by a square or cube (16 December 2026)

For distinct odd primes \(p,r\), all \(a\ge1\) and \(b\ge0\), and \(c=2,3\), deleting \(C_{2^b}\) from an odd-cardinality spectral pair in \(C_{2^b}\times C_{p^a}\times C_{r^c}\) is injective on both members and preserves the **given** projected spectral pair. There is no restriction on which prime is larger. Spectrality and translational tiling are consequently equivalent for odd-cardinality sets in these groups, using the known odd-order result of Malikiosis after projection. The paper includes the complete arbitrary-power-by-square proof in its appendix.

- [Full proof (PDF)](arbitrary-cube.pdf) · [Proof map](arbitrary-cube.md) · [LaTeX](arbitrary-cube.tex)

The result does not cover general even cardinalities or the real-line conjecture. The two-fourth-power theorem below is separate.

## Quintic-by-square and quintic-by-cubic extensions (16 December 2026)

For distinct odd primes \(p,r\), arbitrary \(b\ge 0\), and \(c=2,3\), projection away from \(C_{2^b}\) preserves both given members of every odd-cardinality spectral pair on \(C_{2^b}\times C_{p^5}\times C_{r^c}\). If the cubed prime \(r\) is the smaller prime, the exponent \(5\) on \(p\) can be replaced by any positive integer. In all these cases an odd-cardinality set is spectral if and only if it tiles.

- [Full proof (PDF)](quintic-cubic.pdf)
- [Source text](quintic-cubic.md) · [LaTeX](quintic-cubic.tex) · [LaTeX body](quintic-cubic-body.tex)

## Two fourth powers (16 December 2026)

Let \(p,r\) be distinct odd primes and \(b\ge0\). Every odd-cardinality spectral pair in \(C_{2^b}\times C_{p^4}\times C_{r^4}\) projects injectively on both sides and preserves the two given masks as an ordinary spectral pair. Consequently, an odd-cardinality subset of this group is spectral if and only if it tiles by translations.

In the disconnected case, a rank bound from the binary Fourier matrix contradicts exact inequalities in the original complex Gram matrices. The connected case uses successive Fourier comparisons and genuine contractions to the smaller quartic-by-cubic theorem.

- [Full proof (PDF)](quartic-quartic.pdf)
- [Source text](quartic-quartic.md) · [LaTeX](quartic-quartic.tex) · [LaTeX body](quartic-quartic-body.tex)

Neither even-cardinality sets nor the real-line conjecture are covered.

**Status:** Exact projection theorem for the listed odd-cardinality cases; not the full Fuglede conjecture.

For odd-size spectral pairs, the projections of both sets past the entire \(2\)-power factor remain injective and preserve the given spectral pairing when the odd group is a prime power, has order \(q^a r\), \(q^2r^2\), \(q^3r^2\), or \(q^3r^3\), or has two odd prime-power factors and one of its primes does not divide the size. Here \(q,r\) are distinct odd primes. In these cases, tiling follows from the corresponding result in the odd-order quotient.

## Quartic-by-cubic extension (16 December 2026)

Let \(q,r\) be distinct odd primes and \(b\ge0\). For an odd-cardinality spectral pair in \(C_{2^b}\times C_{q^4}\times C_{r^3}\), both projections onto the odd factor are injective and **the two given projected sets form a spectral pair**. There is no requirement on which prime is larger. The odd quotient therefore tiles by the two-prime tiling theorem, and its complement lifts to a tiling of the original cyclic group.

- [Proof for \(q<r\) (PDF)](quartic-cubic-small-prime.pdf) · [LaTeX](quartic-cubic-small-prime.tex)
- [Proof for \(q>r\) (PDF)](quartic-cubic-large-prime.pdf) · [LaTeX](quartic-cubic-large-prime.tex)
- [Expanded calculations (PDF)](appendices-standalone.pdf) · [LaTeX](appendices-standalone.tex)
- [Exact Appendix C checker](verify_binary_example.py): binary compatibility alone does not imply ordinary spectrality.

These statements cover the finite cyclic spectral-to-tiling implication at odd cardinality, not even-sized pairs or the problem on the real line.

## Earlier cases

- [Quartic-by-square extension (PDF)](quartic-square.pdf) and [proof](quartic-square.md)
- [Extension to both odd exponents three (PDF)](cubic-cubic.pdf)
- [Extension proof](cubic-cubic.md) and [exact checker for the obstruction to binary compatibility alone](verify_binary_obstruction.js)
- [Original note (PDF)](note.pdf)
- [Proof](solution.md)
- [Earlier odd-prime elimination note](../fuglede-odd-prime-power-elimination/)

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** GPT-6.3 Astra (Max) assisted with the proof and manuscript. **AI review:** OpenAI Dot independently reviewed the projection and contraction arguments, both higher-exponent cases, and the missing-prime reduction.

[Supplementary reproducibility details](reproduction.md).
