#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# The v4.28 default cache address has since changed. Fetch only our imports.
export MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4-master}"
lake --version
lake env lean --version
mapfile -t imports < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ { print $2 }' Hawkins/*.lean | sort -u)
lake exe cache get "${imports[@]}"
lake build
lake env lean Audit.lean
# Replay one module at a time to bound memory use.
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Hawkins
