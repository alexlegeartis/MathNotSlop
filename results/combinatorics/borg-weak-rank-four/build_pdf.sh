#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TEXINPUTS="../../../templates/latex:${TEXINPUTS:-}:"
python3 assemble.py
pandoc --no-highlight --from=markdown+tex_math_single_backslash+autolink_bare_uris --to=latex body.md > body.tex
python3 - <<'PY'
from pathlib import Path
import re
p=Path('body.tex')
p.write_text(re.sub(r'\\([A-Z])(?![a-zA-Z])',lambda m:r'\ensuremath{\setminus}'+m[1],p.read_text()))
PY
if [ -f pdflatex.fmt ]; then
    export TEXMF="{/usr/share/texmf,/usr/share/texlive/texmf-dist}" TEXFORMATS=".;" TEXFONTMAPS=".;"
    pdftex -fmt=pdflatex -progname=pdflatex -halt-on-error -interaction=nonstopmode note.tex
    pdftex -fmt=pdflatex -progname=pdflatex -halt-on-error -interaction=nonstopmode note.tex
else
    pdflatex -halt-on-error -interaction=nonstopmode note.tex
    pdflatex -halt-on-error -interaction=nonstopmode note.tex
fi
