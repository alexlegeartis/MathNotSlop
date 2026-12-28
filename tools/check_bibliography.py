"""Flag research commentary in bibliographic-note fields for editorial review.

This is a screening tool: it does not rewrite citations or treat a chapter's
bibliographic identity as an error. Verify each flagged field against the body.
"""
import argparse
from pathlib import Path
import re
import sys

FIELD = re.compile(r"(?im)(?:^|,)\s*(note|annote|annotation)\s*=\s*")
ENTRY = re.compile(r"(?is)@[a-z]+\s*\{\s*([^,\s]+)\s*,")
COMMENTARY = re.compile(
    r"\b(?:historical prize|prize conjecture|bounty|reward offered|"
    r"bibliographic antecedent|full text not accessed|proof role|"
    r"not (?:yet )?(?:proved|verified|accessed)|"
    r"exact (?:question|conjecture)|"
    r"question (?:appears|is cited|was posed)|"
    r"problem (?:appears|is cited)|"
    r"already (?:proves|contains|settles|solves)|"
    r"refutes? (?:the|conjecture)|solves? (?:remark|conjecture|problem|question)|"
    r"counterexample|partial result|classical half|whole-covariogram result|"
    r"critical prediction|proof at repository revision|"
    r"see the source.s AI declaration|referenced in .*related discussion)\b", re.I)
LOCATOR = re.compile(
    r"(?<![A-Za-z])(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|"
    r"Conjectures?|Problems?|Questions?|Remarks?|Sections?|Examples?|"
    r"Definitions?|Figures?|Eq(?:uation)?s?\.|slides?|p{1,2}\.)"
    r"\s*(?:~)?(?:[A-Z]?\d|\([a-z0-9])", re.I)


def fields(text):
    """Return (citation key, field, value, line) without destroying TeX braces."""
    for match in FIELD.finditer(text):
        start = match.end()
        if start >= len(text):
            continue
        delim, i = text[start], start + 1
        if delim == "{":
            depth = 1
            while i < len(text) and depth:
                if text[i] == "{" and text[i-1] != "\\":
                    depth += 1
                elif text[i] == "}" and text[i-1] != "\\":
                    depth -= 1
                i += 1
            if depth:
                continue
            value = text[start+1:i-1]
        elif delim == '"':
            while i < len(text) and not (text[i] == '"' and text[i-1] != "\\"):
                i += 1
            value = text[start+1:i]
        else:
            continue
        keys = list(ENTRY.finditer(text[:match.start()]))
        yield (keys[-1][1] if keys else "unknown", match[1].lower(), value,
               text.count("\n", 0, match.start()) + 1)


def generic_link_label(value):
    """Detect only a complete boilerplate href label, not a title or sentence."""
    def group(start):
        if start >= len(value) or value[start] != "{":
            return None, start
        depth, i = 1, start + 1
        while i < len(value) and depth:
            if value[i] == "{" and value[i - 1] != "\\":
                depth += 1
            elif value[i] == "}" and value[i - 1] != "\\":
                depth -= 1
            i += 1
        return (value[start + 1:i - 1], i) if not depth else (None, i)

    for match in re.finditer(r"\\href\s*", value):
        _, i = group(match.end())
        while i < len(value) and value[i].isspace():
            i += 1
        label, _ = group(i)
        if label is None:
            continue
        label = re.sub(r"\\(?:textit|textbf|texttt|textrm|emph|mbox|nolinkurl)\s*(?=\{)", "", label)
        label = label.replace("{", "").replace("}", "").replace("~", " ")
        if " ".join(label.split()).casefold() in {"online version", "full text"}:
            return True
    return False


def inspect(path):
    for key, field, value, line in fields(path.read_text(encoding="utf-8")):
        if generic_link_label(value):
            yield line, key, field, "generic bibliography link label; use DOI, arXiv identifier or linked title", value
        elif COMMENTARY.search(value):
            yield line, key, field, "research commentary", value
        elif LOCATOR.search(value):
            yield line, key, field, "claim locator (review; bibliographic item identifiers are allowed)", value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--strict", action="store_true", help="exit nonzero on any review flag")
    args = parser.parse_args()
    warnings = 0
    for path in args.paths:
        targets = sorted(path.rglob("refs.bib")) if path.is_dir() else [path]
        for target in targets:
            for lineno, key, field, reason, value in inspect(target):
                warnings += 1
                print(f"{target}:{lineno}: {key} {field}: {reason}: {' '.join(value.split())}")
    print(f"{warnings} bibliography fields require editorial review", file=sys.stderr)
    return int(args.strict and warnings > 0)


if __name__ == "__main__":
    sys.exit(main())
