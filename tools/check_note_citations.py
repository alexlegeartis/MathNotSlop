#!/usr/bin/env python3
"""Reject an umbrella self-reference in individual SLOP research notes.

CITATION.bib and shared external citation metadata are deliberately excluded.
The neutral collection imprint and genuine citations of separate works are fine.
"""
import argparse
from pathlib import Path
import re
import sys

KEY = re.compile(r"\bkravatskiy2026slop\b", re.I)
TITLE = re.compile(
    r"\bSLOP\s*[:：]\s*AI[\s\-‐‑–—]*Led\s+Research\s+on\s+Small\s+and\s+Large\s+Open\s+Problems\s+in\s+Mathematics\s+at\s+Scale\b",
    re.I,
)
MD_REFS = re.compile(r"^\s*#{1,6}\s+(?:References|Bibliography)\s*$|class=[\"']?csl-entry|\{#ref-", re.I | re.M)
TEX_REFS = re.compile(r"\\begin\{thebibliography\}|\\bibitem\b", re.I)


def active_tex(s):
    # TeX comments do not create an actual citation.
    return re.sub(r"(?m)(?<!\\)%[^\n]*", "", s)


def normalized(s):
    return re.sub(r"[{}]", "", re.sub(r"\s+", " ", s))


def inspect(source):
    source = Path(source)
    if source.name != "note.tex":
        raise ValueError(f"{source}: expected an individual note.tex, not the collection bibliography")
    for path in (source, source.with_name("refs.bib"), source.with_name("proof.md")):
        if not path.is_file():
            continue
        s = path.read_text(encoding="utf-8")
        if path.suffix == ".tex":
            s = active_tex(s)
        if KEY.search(s):
            yield f"{path}: remove umbrella key kravatskiy2026slop from research note"
        # Catch alternate-key copies of the umbrella work in research references,
        # without treating an ordinary running-text mention as a bibliography entry.
        if path.name == "refs.bib":
            scope = s
        elif path.suffix == ".tex":
            match = TEX_REFS.search(s)
            scope = s[match.start():] if match else ""
        else:
            match = MD_REFS.search(s)
            scope = s[match.start():] if match else ""
        if TITLE.search(normalized(scope)):
            yield f"{path}: remove the SLOP umbrella title from individual note References"


def check_note(source):
    errors = list(inspect(source))
    if errors:
        raise ValueError("\n".join(errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    errors = []
    notes = []
    for path in args.paths:
        if path.is_dir():
            notes.extend(sorted(path.rglob("note.tex")))
        else:
            notes.append(path)
    for source in notes:
        errors.extend(inspect(source))
    for error in errors:
        print(error, file=sys.stderr)
    print(f"{len(notes)} note files checked; {len(errors)} umbrella-reference flags")
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main())
