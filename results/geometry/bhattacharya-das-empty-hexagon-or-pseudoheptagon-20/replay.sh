#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
if [ "$#" -ne 2 ]; then printf '%s\n' "usage: $0 /path/to/picosat-965 /path/to/drat-trim" >&2; exit 2; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
python3 verify.py witness
python3 verify.py atlas
python3 verify.py cnf >"$work/case20.cnf"
cc -O3 -DNDEBUG -DTRACE -I"$1" picosat-rup.c "$1/picosat.c" -o "$work/picosat-rup"
"$work/picosat-rup" "$work/case20.cnf" "$work/pico.rup"
sed '1d' "$work/pico.rup" >"$work/case20.drat"
( cd "$work"; printf '%s  %s\n' ed8e40b0b8ed61b20e896a29a2d9dda46acd345ae94528fde0b903ce02007d08 case20.cnf 21c049374dbcd03352b87f09aac0c7350323af6a58bb98049fd279a24eb3d45e case20.drat | sha256sum -c )
"$2" "$work/case20.cnf" "$work/case20.drat" -I -f -U
