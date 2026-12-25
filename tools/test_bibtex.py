"""Regression tests for the shared note builder, using real BibTeX styles."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from build_note import build, run_bibtex


class BibliographyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.aux = self.root / "build" / "note.aux"
        self.aux.parent.mkdir()
        (self.root / "refs.bib").write_text(r"""
@misc{raw, author={Smith, Jane}, year={2026}, title={On Ptolemy's theorem in Euclidean geometry and AI for $L_p$}}
@misc{safe, author={Smith, Jane}, year={2025}, title={On {Ptolemy}'s theorem in {Euclidean} geometry and {AI} for {$L_p$}}}
""")

    def test_inline_bibliography(self):
        self.aux.write_text(r"\relax")
        self.assertFalse(run_bibtex(self.aux, self.root, {}))

    @unittest.skipUnless(shutil.which("bibtex") and shutil.which("kpsewhich"), "needs BibTeX")
    def test_title_case(self):
        for style in ("plain", "alpha", "unsrt", "abbrv"):
            with self.subTest(style=style):
                self.aux.write_text("\\citation{*}\n\\bibstyle{" + style + "}\n\\bibdata{refs}\n")
                self.assertTrue(run_bibtex(self.aux, self.root, os.environ))
                bbl = self.aux.with_suffix(".bbl").read_text()
                for word in ("Ptolemy", "Euclidean", "AI", "$L_p$"):
                    self.assertEqual(bbl.count(word), 2)
                log = self.aux.with_suffix(".blg").read_text()
                self.assertIn("Protect capitals with braces in the title of raw", log)
                self.assertNotIn("title of safe", log)

    @unittest.skipUnless(all(shutil.which(x) for x in ("pdflatex", "bibtex", "kpsewhich", "pdftotext")),
                         "needs TeX Live and pdftotext")
    @patch("build_note.registry", return_value={})
    def test_pdf_uses_fresh_bibliography(self, _registry):
        tex = self.root / "note.tex"
        tex.write_text(r"""
\documentclass[12pt]{article}
\usepackage{slopnote}
\title{Test}\author{Author}\date{}
\begin{document}
\maketitle
See \cite{raw}.
\bibliographystyle{plain}
\bibliography{refs}
\end{document}
""")
        stale = tex.with_suffix(".bbl")
        stale.write_text(r"\begin{thebibliography}{1}\bibitem{raw}Stale.\end{thebibliography}")
        build(tex)
        pdf = subprocess.check_output(["pdftotext", tex.with_suffix(".pdf"), "-"], text=True)
        self.assertIn("Ptolemy", pdf)
        self.assertIn("Euclidean", pdf)
        self.assertNotIn("Stale", pdf)
        self.assertIn("Stale", stale.read_text())


if __name__ == "__main__":
    unittest.main()
