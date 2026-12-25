"""Run from the repository root with python3 -m unittest discover -s preprint."""
import re
import tempfile
import unittest
from pathlib import Path

import build
from validate import appendix_outline


class VolumeTest(unittest.TestCase):
    def test_article_bookmarks(self):
        front = [[1, 'SLOP', 1], [2, 'Article', 2], [3, 'Example', 3]]
        notes = [[1, 'Mathematical notes', 6], [2, 'A. Geometry', 6], [3, 'Note 3. Test', 6]]
        self.assertEqual(appendix_outline(front + [[1, 'Contents', 5]] + notes), (5, notes))
        self.assertEqual(appendix_outline(front[:1] + [[1, 'Contents', 2]] + notes), (2, notes))
        with self.assertRaises(ValueError):
            appendix_outline(front + notes)

    def test_namespace(self):
        src = (r'\label{main} \eqref{main} \ref{main} \cite[Thm.~2]{a, b} '
               r'\bibitem[A]{a} \bibitem{b} \href{https://example.org/a}{a}')
        self.assertEqual(build.prefix(src, 14),
                         r'\label{n14-main} \eqref{n14-main} \ref{n14-main} \cite[Thm.~2]{n14-a,n14-b} '
                         r'\bibitem[A]{n14-a} \bibitem{n14-b} \href{https://example.org/a}{a}')

    def test_fields(self):
        fields = build.metadata(r'\title[Short]{A \textit{nested} title with \{braces\}}\author{Someone}')
        self.assertEqual(fields['title'], [r'A \textit{nested} title with \{braces\}'])
        self.assertEqual(fields['author'], ['Someone'])

    def test_theorems(self):
        common = {}
        source = (r'\newtheorem{theorem}{Theorem}\newtheorem{lemma}[theorem]{Lemma}'
                  r'\begin{document}\title{Test}\author{Ada}\begin{abstract}Abstract\end{abstract}'
                  r'\maketitle\begin{lemma}\label{lem}Proof\end{lemma}\end{document}')
        for n in [10, 11]:
            article, _ = build.note(n, source, 'test', common)
            self.assertIn(r'\setcounter{bktheoremplain}{0}', article)
            self.assertIn(r'\begin{bklemmatheoremplain}', article)
            self.assertIn(r'\begin{abstract}Abstract\end{abstract}', article)
            self.assertIn(r'\label{n' + str(n) + '-lem}', article)
        self.assertEqual(len(common), 2)

    def test_inputs_stay_in_note(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / 'note'
            directory.mkdir()
            (directory.parent / 'other.tex').touch()
            with self.assertRaises(ValueError):
                build.resource('../other.tex', directory)

    def test_snapshot(self):
        rows = build.catalogue()
        pilot = build.sample(rows)
        self.assertEqual(len(pilot), 50)
        self.assertEqual({row[0] for row in pilot.values()}, {row[0] for row in rows.values()})
        self.assertTrue({110, 226, 240, 402}.issubset(pilot))
        raw = rows[110][2]
        self.assertIn(r'\title{The Skolem Problem from Effective Vojta}', raw)
        article, _ = build.note(110, raw, 'skolem-effective-vojta', {})
        original = raw[raw.index(r'\begin{abstract}'):raw.index(build.END)]
        self.assertIn(original, re.sub(r'\\label\{n110-', r'\\label{', article))
        self.assertLess(article.index('Editorial note'), article.index(r'\begin{abstract}'))


if __name__ == '__main__':
    unittest.main()
