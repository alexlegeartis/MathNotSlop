# The empty hexagon or seven-vertex pseudo-triangle threshold (2010)

**Result:** \(E(6,7)=20\). See [solution.md](solution.md) and [note.pdf](note.pdf). The 2010 question is in [Bhattacharya–Das, §5.4](https://arxiv.org/pdf/1011.0517v1#page=13). The result concerns empty polygons, not \(F(6,7)\).

## Replay

~~~sh
./replay.sh /path/to/picosat-965 /path/to/drat-trim
~~~

The script generates the DIMACS problem, checks the witness and local atlas, produces the exact ASCII certificate with PicoSAT 965, checks its digest, and feeds it to DRAT-trim. See the [verification transcript](replay.log). Some upstream builds of DRAT-trim do not have the `-U` option; these can check the same file as ordinary DRAT.

- DIMACS SHA-256: `ed8e40b0b8ed61b20e896a29a2d9dda46acd345ae94528fde0b903ce02007d08`.
- ASCII RUP SHA-256 (excluding PicoSAT's `%RUPD32` header): `21c049374dbcd03352b87f09aac0c7350323af6a58bb98049fd279a24eb3d45e`.
- Local orientation table SHA-256: `595098e1afee387203ff701f6d1730539f762f0d61a4181cb5dcb53f65a37fba`.

The ASCII refutation can be regenerated with PicoSAT 965 in RUP trace mode. Strip the first `%RUPD32` line before replay. It contains 344,939 clause lines, including the final empty clause. No Lean formalization is asserted.

The companion calculation is [the 3-convex threshold $N(3,6)=19$](../bhattacharya-das-3-convex-empty-hexagon/).

Assisted by OpenAI Dot.
