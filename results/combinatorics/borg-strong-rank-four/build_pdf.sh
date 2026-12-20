#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TEXINPUTS="../../../templates/latex:${TEXINPUTS:-}:"
if [ -f pdflatex.fmt ]; then
  export TEXMF="{/usr/share/texmf,/usr/share/texlive/texmf-dist}" TEXFORMATS=".;" TEXFONTMAPS=".;"
  pdftex -fmt=pdflatex -progname=pdflatex -halt-on-error -interaction=nonstopmode note.tex
  pdftex -fmt=pdflatex -progname=pdflatex -halt-on-error -interaction=nonstopmode note.tex
else
  pdflatex -halt-on-error -interaction=nonstopmode note.tex
  pdflatex -halt-on-error -interaction=nonstopmode note.tex
fi
