#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
if [ "$#" -ne 2 ]; then printf '%s\n' "usage: $0 /path/to/picosat-965 /path/to/drat-trim" >&2; exit 2; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
python3 verify.py witness
python3 verify.py cnf >"$work/n36.cnf"
cc -O3 -DNDEBUG -DTRACE -I"$1" picosat-rup.c "$1/picosat.c" -o "$work/picosat-rup"
"$work/picosat-rup" "$work/n36.cnf" "$work/pico.rup"
sed '1d' "$work/pico.rup" >"$work/n36.drat"
( cd "$work"; printf '%s  %s\n' c24aae1a8a44ee69fac06aec409644e6ae82ed42577126673f170558c777fda9 n36.cnf 44308eda9c9d5a73361d9c7b1b92e952fccbab7b296679801a99438cadfe4c35 n36.drat | sha256sum -c )
"$2" "$work/n36.cnf" "$work/n36.drat" -I -f -U
