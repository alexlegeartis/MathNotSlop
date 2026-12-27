from pathlib import Path
import tempfile
import unittest
from check_note_citations import inspect


class UmbrellaCitationTests(unittest.TestCase):
    def run_case(self, tex, bib="", md="", citation=""):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "note.tex").write_text(tex)
            (d / "refs.bib").write_text(bib)
            (d / "proof.md").write_text(md)
            (d / "CITATION.bib").write_text(citation)
            return list(inspect(d / "note.tex"))

    def test_external_metadata_and_neutral_imprint(self):
        self.assertEqual(self.run_case(
            r"\slopcredit{Research led by OpenAI Dot}",
            "@article{actual, title={A prior mathematical result}}",
            "Part of SLOP: Solving Small and Large Open Problems",
            "@misc{kravatskiy2026slop,title={SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale}}",
        ), [])

    def test_cite_and_nocite(self):
        for command in ("cite", "nocite"):
            self.assertTrue(self.run_case("\\" + command + "{kravatskiy2026slop}"))

    def test_references_alternate_key(self):
        title = "{SLOP}: {AI}-Led Research on Small and Large Open Problems in Mathematics at Scale"
        self.assertTrue(self.run_case("Text", "@misc{other, title={" + title + "}}"))
        self.assertTrue(self.run_case(r"\begin{thebibliography}{1}\bibitem{other} " + title))
        self.assertTrue(self.run_case("Text", "", "# References\n" + title))
        self.assertFalse(self.run_case("Text", "", "The project is " + title))

    def test_comment(self):
        self.assertEqual(self.run_case(r"% \nocite{kravatskiy2026slop}"), [])

    def test_scoped_raw_markdown_citation(self):
        self.assertTrue(self.run_case("Text", "", "Part of collection [@kravatskiy2026slop]."))


if __name__ == "__main__":
    unittest.main()
