#!/usr/bin/env python3
"""Audit implementation-specific wording and conversational abstract openings.

The research files are scanned, not READMEs or supplementary certificates.
Matches are editorial candidates, not automatic errors: a programming language
may be an essential part of the original problem, or occur in a genuine citation.
"""
import argparse
import hashlib
import re
from pathlib import Path

SCIENTIFIC_FILES = {"note.tex", "body.tex", "proof.md", "solution.md"}
IMPLEMENTATION = re.compile(
    r"\b(?:python(?:3)?|javascript|sympy|numpy|scipy|matlab|sagemath|bigint)\b|"
    r"\bnode\.js\b|\blake build\b|\blake env lean\b|(?<!\w)C\+\+(?:\d+)?|(?<!\w)g\+\+|"
    r"\.(?:py|cpp|js|cjs|mjs|jl|sh|sage|ipynb)(?=$|[^\w])", re.IGNORECASE
)


ABSTRACT_OPENING = re.compile(
    r"(?m)(?:\\begin\{abstract\}|^\s*\#{1,6}\s+Abstract\s*$|"
    r"^\s*\*\*Abstract\*\*:?)\s*(?:\\textbf\{|\*\*)?"
    r"(?:Yes|No)(?:\}|\*\*)?[.!:;,](?:\s|$)",
    re.IGNORECASE,
)


# Review status belongs in AI Reviewers, not the first-page credit.
REVIEW_IN_CREDIT = re.compile(
    r"(?i)(?:\\slopcredit\{[^}\n]*independently reviewed|"
    r"(?:Research led by|Assisted by) OpenAI Dot(?:;|,| and|\.)"
    r"\s*[^.\n]*independently reviewed)"
)


# The original Merino–Mička–Mütze challenge is explicitly about code length.
# Preserve only these reviewed statements of its requirement and result.
CODE_LENGTH_PRIZE = "merino-micka-mutze-middle-levels-compact-gray-code"
REVIEWED_PRIZE_LINES = {
    "428ec6cf3943e1f20e4a6a4a299f189ecf07b23840dbb689a2f049a03a7e6fe4",
    "40370ee48003a64ea7273296ef0229fe5a1194b6c71e688f3ea778250276f5e7",
    "a4cdf1762955a682b9db20794e2208948097c473111af84bbd4beaa495802534",
    "c23bec1c4c74a18016ddb31e42ae3e42f92f6483999bdbfa4068d42a8d3734cf",
}


def inspect(path):
    text = path.read_text(encoding="utf-8", errors="replace")
    for match in ABSTRACT_OPENING.finditer(text):
        yield text.count("\n", 0, match.end()) + 1, "Conversational abstract opening; state the mathematical result directly."
    for n, line in enumerate(text.splitlines(), 1):
        if REVIEW_IN_CREDIT.search(line):
            yield n, "Review status in the AI credit line; move it to AI Reviewers."
        if IMPLEMENTATION.search(line) and not line.lstrip().startswith("%"):
            if path.parent.name == CODE_LENGTH_PRIZE and hashlib.sha256(line.strip().encode()).hexdigest() in REVIEWED_PRIZE_LINES:
                continue
            yield n, line.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--strict", action="store_true", help="fail on any candidate; use for new notes after editorial review")
    args = parser.parse_args()
    files = ([args.path] if args.path.is_file() else sorted(p for p in args.path.rglob("*") if p.is_file() and (p.name in SCIENTIFIC_FILES or p.suffix == ".tex")))
    hits = [(p, n, line) for p in files for n, line in inspect(p)]
    for p, n, line in hits:
        print(f"{p}:{n}: review scientific exposition: {line[:160]}")
    print(f"Checked {len(files)} scientific files; {len(hits)} editorial candidates.")
    return int(args.strict and bool(hits))


if __name__ == "__main__":
    raise SystemExit(main())
