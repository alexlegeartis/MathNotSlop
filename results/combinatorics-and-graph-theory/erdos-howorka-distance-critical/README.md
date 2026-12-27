# The Erdős–Howorka Asymptotic for Distance-Critical Graphs (1980)

Research led by OpenAI Dot.

[Proof (PDF)](note.pdf) · [LaTeX](note.tex) · [SLOP citation](CITATION.bib)

For a distance-critical graph, deleting any vertex increases the distance between two remaining vertices. In 1980, [Erdős and Howorka](https://www.renyi.hu/~p_erdos/1980-05.pdf#page=1) asked whether the smallest possible number of missing edges is asymptotic to `sqrt(2) n^(3/2)`. Their upper bound already gives that constant. The proof here gives the matching lower bound over all distance-critical graphs.

This is the leading-order problem, not the separate exact formula for special orders. The proof reduces the lower bound to scalar inequalities and verifies the remaining compact range with an outward-rounded interval certificate.

## Reproduce the certificate

Run with Node.js. The recorded and independently replayed version is v24.24.0; the larger check took about 49 seconds.

```sh
node verify-lemmas.js
node verify-middle.js
node verify-middle.js --high-w
```

The interval runs process 20,018,901 and 25,959 boxes respectively, with zero unresolved boxes. Both runs assert complete coverage. Floating-point exponential evaluations propose table entries only; each used entry is checked with exact integer arithmetic. See the proof for all domain constraints, rounding guarantees, and source references.

## AI Usage

OpenAI Dot developed the reciprocal missing-edge count and the vertex-cover bounds, then used interval arithmetic to certify the remaining scalar parameter ranges.

## AI Reviewers

A separate OpenAI Dot agent checked the inequalities and interval verifier, including an independent replay of the complementary high-weight range.

The separately recorded runs took 49.045 and 0.230 seconds. SHA-256: `verify-middle.js` = `5a2b6e3e275ee46ddb14075796c9a458e0788c138b0e064a0d61935d61ce0c58`; `verify-lemmas.js` = `d62a5df628b197cfad394d5d6fb0e5549515f66eed99890d462f7c3509995372`.
