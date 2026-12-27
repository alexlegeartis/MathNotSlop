# Erdős Problem 137 for three through fourteen consecutive factors (1980)

## Explicit bounds on the full search

A separate proof reduces the full question to a finite, explicitly bounded search. If a powerful product of length \(L\ge5\) starts at \(n\), then \(L<n\) and \(n^8\le27K\), where \(K\) is a specified cutoff from the verified integer \(abc\) estimate. This bound is too large for a direct exhaustive search. It does not show that the finite set is empty.

- [Joint cutoff proof (PDF)](joint-cutoff.pdf) · [LaTeX](joint-cutoff.tex)

## Fourteen consecutive factors

**Theorem.** Every product of fourteen consecutive positive integers has a prime divisor of exponent one.

For starts at least \(2^{62}\), the powerful-progressions theorem and an exact generalized Pell enumeration leave 2,299 starts, each with an explicit simple prime. Below that cutoff, the exact CRT enumeration excludes all 1,385,378 proposals passing the local tests. The unrestricted problem remains open.

- [Proof (PDF)](length-fourteen.pdf) · [LaTeX](length-fourteen.tex) · [Source, witnesses, and reproducible transcripts](length-fourteen-replay.tar.xz)

Assisted by OpenAI Dot.

## Thirteen consecutive factors

**Theorem.** Every product of thirteen consecutive positive integers has a prime divisor of exponent one.

Six shifted quadratic progressions and generalized Pell equations reduce the large starts to 2,424 explicit witnesses. Below \(2^{62}\), the exact scan excludes all 1,173,105 candidates passing the source congruences. The complete replay rebuilds and reproduces both computations. The unrestricted problem remains open.

- [Proof (PDF)](length-thirteen.pdf) · [LaTeX](length-thirteen.tex)
- [Reproduction archive](length-thirteen-replay.tar.xz) · [Large-start witnesses](length-thirteen-witnesses.txt) · [Small-start receipt](length-thirteen-receipt.txt)

## Twelve consecutive factors

**Theorem.** Every product of twelve consecutive positive integers has a prime divisor of exponent one.

Three shifted quadratic progressions and an exact generalized Pell search exclude all large starts: all 1,050 remaining starts have an explicit simple prime. The exact scan below \(2^{60}\) excludes all 3,177,268 congruence proposals. The unrestricted problem remains open.

- [Proof (PDF)](length-twelve.pdf) · [LaTeX](length-twelve.tex)
- [Reproduction archive](length-twelve-replay.tar.xz) · [Large-start witnesses](length-twelve-witnesses.txt) · [Small-start receipt](length-twelve-receipt.txt)

## Ten and eleven consecutive factors

**Theorem.** Every product of ten or eleven consecutive positive integers has a prime divisor of exponent one.

For ten factors, the shifted quadratic progression excludes all large starts using 337 exact witnesses. The finite scan below \(2^{65}\) excludes all 211,711,212 starts passing the local tests. For eleven factors, the results for three through ten imply a contradiction in every residue class modulo 44,100. The unrestricted problem remains open.

- [Proof (PDF)](length-ten-eleven.pdf) · [LaTeX](length-ten-eleven.tex)
- [Reproduction archive](length-ten-eleven-replay.tar.xz) · [Large-start witnesses](length-ten-witnesses.txt) · [Small-start receipt](length-ten-receipt.txt)

## Nine consecutive factors

**Theorem.** Every product of nine consecutive positive integers has a prime divisor of exponent one.

A quadratic progression and a generalized Pell computation exclude starts at least \(2^{65}\): every one of 326 surviving starts has an explicit prime of exponent one. The exact smaller-start enumeration visits 339,864,906 congruence representatives, of which 219,966,324 pass the full local tests. None survives the prime or cofactor test. The unrestricted problem remains open.

- [Proof (PDF)](length-nine.pdf) · [LaTeX](length-nine.tex)
- [Reproduction archive](length-nine-replay.tar.xz) · [Large-start prime witnesses](length-nine-witnesses.txt) · [Small-start receipt](length-nine-receipt.txt)

## Eight consecutive factors

**Theorem.** Every product of eight consecutive positive integers has a prime divisor of exponent one.

The weighted progression inequality and exact Pell-type computations bound one of the middle terms by \(2^{90}\). The finite verification covers 766 ranges. Each of the five surviving starts has a prime divisor of exponent one in the eight-term product. The unrestricted problem remains open.

- [Proof (PDF)](length-eight.pdf) · [LaTeX](length-eight.tex)
- [Code, count tables, and all 766 receipts](length-eight-replay.tar.xz) · [Five exact witnesses](length-eight-witnesses.txt)

## Six and seven consecutive factors

**Theorem.** Every product of six or seven consecutive positive integers has a prime divisor of exponent one.

For six factors, two families of congruence classes survive the length-four and length-five results. The weighted progression inequality and a generalized Pell computation bound the central term by \(2^{108}\). The subsequent exact computation covers 766 ranges and leaves 19 distinct starts. Each has an explicit prime of exponent one. For seven factors, removing an endpoint prime to 5 would leave a powerful six-term product if the original product were powerful.

- [Proof (PDF)](length-six-seven.pdf) · [LaTeX](length-six-seven.tex)
- [Code, count tables, and all 766 receipts](length-six-seven-replay.tar.xz) · [19 exact witnesses](length-six-seven-witnesses.txt)

This proves the two stated lengths, not the unrestricted question.

## An earlier restriction for six factors

If the product is powerful, at least five of the six factors each have a prime \(p\ge7\) to an odd exponent. The proof maps the remaining case to 840 classes of generalized Pell equations. All 444 candidate starts have an exact exponent-one prime witness. This restriction is superseded by the full result above.

- [Proof (PDF)](length-six-pell.pdf) · [LaTeX](length-six-pell.tex)
- [Exact Python verifier](length-six-verify.py) · [444 witnesses](length-six-witnesses.txt)

## Five consecutive factors

**Corollary.** Every product of five consecutive positive integers has a prime divisor of exponent one.

**Proof.** In a block of five consecutive integers, at least one endpoint is not divisible by \(3\): the two endpoints differ by \(4\). Remove such an endpoint. By the length-four theorem below, some prime occurs to exponent one in the remaining product. This prime is not \(2\), since the four consecutive factors contain two even numbers. If it is \(3\), the removed endpoint does not contribute to its exponent. If it is at least \(5\), it cannot divide two entries of the original block, whose largest difference is \(4\). In either case the exponent is still one in the product of all five factors. \(\square\)

The case of five uses only the result for four.

The [separate large-width result](../erdos-137-long-blocks/) determines the minimum number of exponent-one primes for all sufficiently large lengths.

## Four consecutive factors

For every positive integer (n), the product (n(n+1)(n+2)(n+3)) has a prime divisor of exponent one. The [length-four proof](length-four.pdf) applies OpenAI’s weighted progression inequality, then exhausts the resulting ranges by exact searches. Every one of 305 final lattice receipts passed independent verification. Across the square and lattice branches, all 26 distinct candidates were excluded by certified primes occurring exactly once.

- [Proof (PDF)](length-four.pdf) · [LaTeX](length-four.tex)
- [Code, logs, and certificates](length-four-replay.tar.xz) · [Replay guide](length-four.md)

## Three consecutive factors

**16 December 2026.** The [complete length-three proof](length-three.pdf) shows that every product of three consecutive positive integers has a prime divisor of exponent one. It has [readable proof text](length-three.md) and [exact replay files](replay/). The length-four extension is separate. The earlier proof below applies when one of the factors is a perfect power.

If at least one of three consecutive positive integers is a perfect power, their product has a prime divisor of exponent one. This extends the earlier center-only result to both endpoints, including both squares and odd prime powers.

- [Note (PDF)](note.pdf)
- [Proof](solution.md)
- [Center cases: code, logs, and certificates](erdos-137-perfect-power-center.tar.gz)
- [Endpoint cases: code, logs, and certificates](ed137-endpoints-replay.tar.gz)
- [Original question and references](https://www.erdosproblems.com/137)

Part of [SLOP](https://mathnotslop.github.io/): Solving Small and Large Open Problems. Posted by Alexey Kravatskiy. Assisted by OpenAI Dot.

**AI usage:** OpenAI Dot with GPT-6.3 Astra (Max) assisted with the proof and finite-verification packages. **AI reviewers:** OpenAI Dot and an independent GPT-6.3 Astra (Max) run checked the analytic reductions, enumerative coverage and exact prime certificates. The ordinary and undefined-behavior-checked endpoint computations agree.

[Supplementary reproducibility details](reproduction.md).

## Additional reproduction details for the length-specific certificates

- Nine consecutive factors: the `caps.py` component of the length-nine reproduction archive checks all twelve rational square-root and logarithm comparisons.
- Six-factor Pell restriction: `length-six-verify.py` reproduces the sorted three-integer witness lines `n p i` and checks their SHA-256 digest `950c0faf5084479b4cde7b55f32d45434edef5e2e5091b643214df9776e669be`. The independent JavaScript replay used a larger seed region and obtained the same witnesses.
- Six/seven consecutive factors: `pell-cap.mjs` in the reproduction archive checks all 90,219 indexed fields and 3,636,038 convergents.
- Ten/eleven consecutive factors: `check_crt.py` reproduces the 1,208 residue classes and `check_upper.py` independently checks the exact field and convergent counts, congruences, and prime witnesses.