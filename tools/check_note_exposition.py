#!/usr/bin/env python3
"""Audit implementation-specific wording in public mathematical prose.

The research files are scanned, not READMEs or supplementary certificates.
Matches are editorial candidates, not automatic errors: a programming language
may be an essential part of the original problem, or occur in a genuine citation.
"""
import argparse
import re
from pathlib import Path

SCIENTIFIC_FILES = {"note.tex", "body.tex", "proof.md", "solution.md"}
IMPLEMENTATION = re.compile(
    r"\b(?:python(?:3)?|javascript|sympy|numpy|scipy|matlab|sagemath|bigint)\b|"
    r"\bnode\.js\b|\blake build\b|\blake env lean\b|(?<!\w)C\+\+(?:\d+)?|(?<!\w)g\+\+|"
    r"\.(?:py|cpp|js|cjs|mjs|jl|sh|sage|ipynb)(?=$|[^\w])", re.IGNORECASE
)


def inspect(path):
    for n, line in enumerate(path.read_text(encoding="utf-8", errors="replace").splitlines(), 1):
        if IMPLEMENTATION.search(line) and not line.lstrip().startswith("%"):
            yield n, line.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--strict", action="store_true", help="fail on any candidate; use for new notes after editorial review")
    args = parser.parse_args()
    files = ([args.path] if args.path.is_file() else sorted(p for p in args.path.rglob("*") if p.is_file() and (p.name in SCIENTIFIC_FILES or p.suffix == ".tex")))
    hits = [(p, n, line) for p in files for n, line in inspect(p)]
    for p, n, line in hits:
        print(f"{p}:{n}: review implementation detail: {line[:160]}")
    print(f"Checked {len(files)} scientific files; {len(hits)} editorial candidates.")
    return int(args.strict and bool(hits))


if __name__ == "__main__":
    raise SystemExit(main())
