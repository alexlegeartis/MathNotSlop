# Erdős #137: length-four replay

[Proof (PDF)](length-four.pdf) · [Download the replay archive](length-four-replay.tar.xz)

The theorem concerns products of four consecutive **positive** integers, not all lengths. This package complements the paper and the earlier length-three proof cited there.

## Verify the recorded run

Extract the archive and enter its `replay/` directory. On Python 3, run `python3 verify.py` in this directory. It checks the direct replays, archived Gaussian digests, and all 305 pinned lattice receipts; it verifies the 26 endpoint certificates with exact arithmetic. `sha256sum -c SHA256SUMS` checks the archive contents. This reproduces checks on the recorded outputs, not the original exhaustive search.

## Re-execute the searches

The standalone C++ sources are in `pell`, `gaussian`, `tail`, `strip`, and `high-lambda`. Build with C++17 (and GMP C++/C libraries where the source includes them). Pell uses the default cap. Gaussian uses the arguments `132 INDEX 64` for indices 1–64. The other three accept `fast` or `reference`.

The lattice design and pruning are in `lattice/AUDIT.md` (written before the run). `lattice/manifest.json` pins toolchain, flags, inputs, independent counts, and binaries; `lattice/coverage.cpp` is a separate enumerator for the expected fields and plans. The included Linux x86-64 binaries are for matching the archived checksums. In the matching toolchain, set a fresh output directory and run the following for each index from 0 through 304:
```
python3 lattice/worker.py --index INDEX --out fresh-receipts \
  --verified-manifest-sha256 99fd4b927c4f42c75d4ceb5f5aefd39600f7f1415d5a79ed05bcbd820cfb3d89
```
Do not use the archived production paths for a new search. A full independent recomputation in another toolchain may give different binary hashes and timing fields; compare mathematical counters and witnesses against the published manifest and preserve the published receipts. `production/supervisor.py` is retained as a historical launch record, not a portable entry point.

Archive SHA-256: `41cd1893b024ca9ddb7bb8dad0b142f494035191a28d291e6160ccd1c8e06125`.
