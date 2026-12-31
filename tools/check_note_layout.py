#!/usr/bin/env python3
"""Check the shared SLOP title imprint and page-number clearance."""
import argparse
import re
import subprocess
import xml.etree.ElementTree as ET

IMPRINT = "Part of SLOP: Solving Small and Large Open Problems"


def check(pdf, number=None):
    xml = subprocess.check_output(["pdftotext", "-bbox-layout", pdf, "-"])
    # Some mathematical glyphs in old font maps extract as XML control bytes.
    xml = re.sub(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]", b"", xml)
    pages = ET.fromstring(xml).findall(".//{*}page")
    if not pages:
        raise ValueError("no pages")
    for index, page in enumerate(pages, 1):
        height = float(page.get("height"))
        width = float(page.get("width"))
        lines = []
        for line in page.findall(".//{*}line"):
            body = " ".join("".join(w.itertext()) for w in line.findall("{*}word"))
            lines.append((float(line.get("yMin")), float(line.get("yMax")),
                          (float(line.get("xMin")) + float(line.get("xMax"))) / 2, body))
        if index == 1:
            # Poppler can split the series and number into different blocks
            # at the quad. Join only fragments of the same printed line.
            top = min((line[0] for line in lines), default=0)
            row = sorted((line for line in lines if line[0] - top < 1),
                         key=lambda line: line[2])
            heading = " ".join(line[3] for line in row)
            suffix = rf" Note {number}" if number else r"(?: Note [1-9][0-9]*)?"
            if (not re.fullmatch(re.escape(IMPRINT) + suffix, heading)
                    or sum(line[3].startswith(IMPRINT) for line in lines) != 1):
                raise ValueError("the first printed line must be the single SLOP imprint")
        folios = [line for line in lines if line[3] == str(index)
                  and abs(line[2] - width/2) < 4 and line[0] > height - 55]
        if len(folios) != 1:
            raise ValueError(f"page {index}: expected one centered page number")
        folio = folios[0]
        bottom = max((line[1] for line in lines if line != folio), default=0)
        if folio[0] - bottom < 12:
            raise ValueError(f"page {index}: less than 12 pt above the page number")
        print(f"page {index}: {folio[0] - bottom:.1f} pt clearance")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf")
    args = parser.parse_args()
    try:
        check(args.pdf)
    except (ValueError, subprocess.CalledProcessError, ET.ParseError) as exc:
        parser.exit(1, f"{args.pdf}: {exc}\n")
