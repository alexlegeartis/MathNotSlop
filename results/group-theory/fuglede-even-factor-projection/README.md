# Removing the Even Factor of a Cyclic Spectral Pair (Fuglede, 1974)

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
