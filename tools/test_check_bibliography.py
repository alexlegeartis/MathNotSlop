import tempfile
from pathlib import Path
import unittest
from check_bibliography import inspect, fields


class BibliographyCommentaryTests(unittest.TestCase):
    def test_metadata_kept(self):
        text = r'''@article{a,
 title={A tale of three couplings},
 note={English translation; arXiv:1234.56789v2},
 doi={10.1/2}
}'''
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'refs.bib'
            p.write_text(text)
            self.assertListEqual(list(inspect(p)), [])

    def test_commentary_and_locator(self):
        text = r'''@article{a, title={A},
 note={Historical prize conjecture in author preprint Section 1.1, p. 4; Theorem 5.1}}
@article{b, title={B}, note={\href{https://example.org}{Corollary 2}}}
@article{c, title={C}, note={Version 2}}'''
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / 'refs.bib'
            p.write_text(text)
            found = list(inspect(p))
            self.assertEqual([x[1] for x in found], ['a', 'b'])
            self.assertEqual(found[0][3], 'research commentary')
            self.assertIn('claim locator', found[1][3])
            self.assertEqual(len(list(fields(text))), 3)


if __name__ == '__main__':
    unittest.main()
