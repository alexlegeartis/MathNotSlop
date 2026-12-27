#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' ./*.lean | sort -u)
lake build "${modules[@]}"
lake env python3 verify.py
