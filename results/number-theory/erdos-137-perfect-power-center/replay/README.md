# Reproducibility package: Erdős Problem 137, k = 3

This package accompanies the proof that the product of three consecutive positive integers always has a prime factor of exponent one. It does not address products of four or more consecutive integers. A powerful product is not the same as three individually powerful integers: when the center is odd, its even neighbors share a factor 2.

## Check the included certificate

Use Python 3 (standard library only), from this directory:

~~~sh
python3 replay.py verify
~~~

The verifier checks the SHA-256 ledger, rational cutoff calculations for the direct tail, interval coverage, solver receipts, candidate reconstructions, and exact simple-odd-prime witnesses for every retained center. The stored receipt check finishes quickly and does not run the C++ searches. To reproduce the counts themselves, run the appropriate solvers below. The receipt hashes detect alteration of the shipped files; they do not replace a replay.

## Which computations are needed?

| Kernel `B` of `N = B^3 r^2` | Checks |
|---|---|
| `2 <= B <= 4097` | All 268 ordinary-low and all 268 missing-low shards. |
| `4098 <= B < 400000` | Both 97-shard high prefixes. The final whole shard ends at `B = 401409`, giving a small verified overlap with the direct tail. |
| `B >= 400000` | Both direct checks, over the analytic ranges ending at `1215014` if 3 does not divide `N`, and `735017` if 3 divides `N`. |

An even center is handled by the step-one case of OpenAI's *Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* (December 14, 2026); the published perfect-power-center result handles the discarded square and cube cases. The paper gives the exact weighted inequality, all three right-neighbor normalizations, the lattice and continued-fraction completeness proof, and the direct-tail cutoff. The relevant OpenAI source is [pinned at d8a83e95](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex), theorem label `A:progression`. The stronger 3-adic bound reuses the proof of `A:weighted` and the rounding in `A:round`.

In each lattice range, the ordinary check covers modes 1 and 2 in both directions and mode 0 with long exponent 2. The complementary check covers mode 0 with long exponent 3 and odd short norm. The frozen original ordinary-high source also attempts an impossible even-short orientation in that last mode. It is retained to document the exact original computation and is **not** counted as coverage of the odd-short orientation. The missing-high companion is the minimal corrected search for that branch. The low solvers use exact certified continued fractions and modular prefilters, with the original cone routine as the small-norm fallback. Their completeness, including the exact continued-fraction intervals and the prime-square lifting, is proved in [low-prefilters.md](low-prefilters.md).

Each lattice bundle consists of the shard name `lo-hi.log`, a newline, and the exact original stdout of that shard, concatenated in range order. All included invocations exited successfully and had empty stderr; the verifier checks the resulting stdout structure and coverage. The last number of each `done` row is elapsed wall time, not part of the mathematical check. The 25 distinct centers retained by the low checks are listed in `data/low-witnesses.tsv` with an odd prime that divides `N - 1` exactly once. Trial primality and the two divisibility checks are independent of any factoring utility.

The direct tail enumerates 3,613,297 admissible raw pairs before squarefree filtering, with zero surviving centers. It first strips the factors 2, which jointly have exponent at least 3 in the product. One executable checks the remaining odd parts by two separate methods: a residue-modulo-prime-square pass and a trial-stripping pass. After all primes below 32768 have been checked and stripped, a remainder smaller than `32768^5` with no smaller prime divisor is powerful exactly when it is a square or cube. Indeed, a powerful number that is neither has an exponent at least five, or distinct factors with exponents at least two and three. Both possibilities would give a remainder at least `32768^5`. Square and cube tests are by exact integer powers and require no probabilistic primality testing or factoring software.

## Rerun the solvers

Requirements: Python 3, GNU-compatible C++17 with signed and unsigned 128-bit integers (tested with g++), and GMP including its C++ headers and library. On Debian or Ubuntu the development package is `libgmp-dev`. Do not disable assertions or enable floating-point fast-math. The low solver's floating estimates only propose intervals, whose signs are verified exactly before use.

~~~sh
# Compile all five programs and test a small omitted-branch regression.
python3 replay.py smoke

# Repeat the short direct computation and independently check its receipts.
python3 replay.py direct --out rerun
python3 scripts/direct_receipts.py rerun/direct-fast.log rerun/direct-referee.log

# Repeat all 730 lattice shards as well as the direct computation.
# This is the substantial computation; choose --jobs for your available CPU.
python3 replay.py all --jobs 4 --out rerun
python3 replay.py verify rerun
~~~

To rerun just one lattice branch, supply `lattices --only ordinary-low` (or `missing-low`, `ordinary-high`, `missing-high`) to the runner. Output is written outside the frozen data directory. A complete rerun may have different elapsed times; the verifier checks its mathematical contents rather than requiring its raw receipt SHA-256 values to match the supplied files. To change the compiler, set the environment variable `CXX`.
