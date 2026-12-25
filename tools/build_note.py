#!/usr/bin/env python3
"""Build a SLOP note with the shared package and verify its PDF layout."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from check_note_layout import check
from note_numbers import registry

ROOT = Path(__file__).resolve().parent.parent


def build(source):
    source = source.resolve(strict=True)
    if source.suffix != ".tex":
        raise ValueError("expected a .tex source file")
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
        for _ in range(2):
            result = subprocess.run(command, env=env, cwd=source.parent,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                sys.stderr.buffer.write(result.stdout)
                result.check_returncode()
        log = (Path(tmp) / (source.stem + ".log")).read_text(errors="replace")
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
