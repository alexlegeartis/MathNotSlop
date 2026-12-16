#!/bin/sh
set -eu
cd "$(dirname "$0")"
for ix in 1 2 3 4; do
  printf '%s\n' "Certificate $ix"
  node "verify/phase$ix.js"
done
