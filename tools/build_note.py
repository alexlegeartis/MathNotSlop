#!/usr/bin/env python3
"""Build a SLOP note with the shared package and verify its PDF layout."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from check_note_layout import check
from check_bibliography import inspect as inspect_bibliography
from note_numbers import registry
from check_note_citations import check_note

ROOT = Path(__file__).resolve().parent.parent


def compact_style(bst):
    """Extend a private copy of plain.bst only when the note opts in."""
    def swap(old, new):
        nonlocal bst
        if bst.count(old) != 1:
            raise ValueError("unrecognized plain.bst for slopplain: " + old)
        bst = bst.replace(old, new)

    swap("ENTRY\n  { address", "ENTRY\n  { address\n    doi\n    archiveprefix\n    eprint\n    url")
    swap("FUNCTION {fin.entry}", r"""FUNCTION {slop.ids}
{ archiveprefix empty$
    'skip$
    { archiveprefix "l" change.case$ "arxiv" =
        'skip$
        { "slopplain expects arXiv eprints in " cite$ * warning$ }
      if$
    }
  if$
  doi empty$ eprint empty$ + #2 =
    'skip$
    { "\slopids{" write$
      doi empty$ 'skip$ { doi write$ } if$
      "}{" write$
      eprint empty$ 'skip$ { eprint write$ } if$
      "}" write$ newline$
    }
  if$
}

FUNCTION {fin.entry}""")
    swap("FUNCTION {fin.entry}\n{ add.period$\n  write$\n  newline$",
         "FUNCTION {fin.entry}\n{ add.period$\n  write$\n  newline$\n  slop.ids")
    swap("FUNCTION {format.title}", r"""FUNCTION {slop.title}
{ doi empty$ eprint empty$ and url empty$ not and
    { "\href{" url * "}{" * swap$ * "}" * }
    'skip$
  if$
}

FUNCTION {format.title}""")
    swap('title "t" change.case$ }', 'title "t" change.case$ slop.title }')
    swap('{ title emphasize', '{ title slop.title emphasize')
    return bst.replace("{thebibliography}", "{slopreferences}")


def run_bibtex(aux, directory, env):
    """Regenerate the bibliography in the build directory, preserving title case."""
    data = aux.read_text(encoding="utf-8")
    if not re.search(r"^\\bibdata\{", data, re.M):
        return False

    for database in re.findall(r"^\\bibdata\{([^}]*)\}", data, re.M):
        for name in database.split(","):
            candidate = directory / (name.strip() + ".bib")
            if candidate.exists():
                for line, key, field, reason, _ in inspect_bibliography(candidate):
                    print(f"{candidate}:{line}: {key} {field}: {reason}; review in running text", file=sys.stderr)
                    if reason.startswith("generic bibliography link label"):
                        raise ValueError("replace generic bibliography link labels with DOI, arXiv identifier, or linked title")

    # Use BibTeX's own parser for nested braces, accents, math and macros.
    # Preserve sorting and name rules. Only slopplain adds compact links.
    style = re.search(r"^\\bibstyle\{(slopplain|plain|alpha|unsrt|abbrv)\}", data, re.M)
    compact = style is not None and style[1] == "slopplain"
    if style:
        name = "plain" if compact else style[1]
        path = subprocess.check_output(["kpsewhich", name + ".bst"], env=env, text=True).strip()
        bst = Path(path).read_text(encoding="utf-8")
        if compact:
            bst = compact_style(bst)
        original = 'title "t" change.case$'
        if bst.count(original) != 1:
            raise ValueError(f"Unrecognized title formatter in {path}")
        keep_case = """title duplicate$ "t" change.case$ =
        'skip$
        { "Protect capitals with braces in the title of " cite$ * warning$ }
      if$
      title"""
        # Standard BibTeX styles require modified versions to have distinct names.
        local = "slopplain" if compact else "slop-" + name
        (aux.parent / (local + ".bst")).write_text(
            bst.replace(original, keep_case), encoding="utf-8")
        data = data[:style.start(1)] + local + data[style.end(1):]
        aux.write_text(data, encoding="utf-8")

    search = env.copy()
    for key in ("BIBINPUTS", "BSTINPUTS"):
        search[key] = os.pathsep.join([".", str(directory), env.get(key, ""), ""])
    subprocess.run(["bibtex", aux.name], cwd=aux.parent, env=search, check=True)
    if compact:
        for line in aux.with_suffix(".blg").read_text(errors="replace").splitlines():
            if "slopplain expects arXiv" in line:
                raise ValueError(line)
    return True


def build(source):
    source = source.resolve(strict=True)
    if source.suffix != ".tex":
        raise ValueError("expected a .tex source file")
    if source.name == "note.tex":
        check_note(source)
    number = registry().get(source.parent.name)
    env = os.environ.copy()
    env["TEXINPUTS"] = (str(ROOT / "templates" / "latex") + os.pathsep
                        + env.get("TEXINPUTS", "") + os.pathsep)
    with tempfile.TemporaryDirectory(prefix=".slop-build-", dir=source.parent) as tmp:
        # Keep the original job name, paths and source file intact.
        input_file = source.name
        if number is not None:
            input_file = rf"\def\slopnotenumber{{{number}}}\input{{{source.name}}}"
        command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                   "-output-directory", tmp, input_file]

        def latex():
            result = subprocess.run(command, env=env, cwd=source.parent,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                sys.stderr.buffer.write(result.stdout)
                result.check_returncode()

        latex()
        if run_bibtex(Path(tmp) / (source.stem + ".aux"), source.parent, env):
            latex()
        latex()
        log = (Path(tmp) / (source.stem + ".log")).read_text(errors="replace")
        if "There were undefined references" in log or "There were undefined citations" in log:
            raise ValueError("unresolved citations or references in the final LaTeX pass")
        if "Overfull \\hbox" in log or "Overfull \\vbox" in log:
            for line in log.splitlines():
                if line.startswith("Overfull "):
                    print(line, file=sys.stderr)
            raise ValueError("fix overfull boxes before publishing")
        checked = Path(tmp) / (source.stem + ".pdf")
        check(str(checked), number)
        checked.replace(source.with_suffix(".pdf"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    for command in ("pdflatex", "pdftotext"):
        if not shutil.which(command):
            parser.exit(1, f"Missing executable: {command}.\n")
    try:
        build(args.source)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{args.source}: {exc}\n")
