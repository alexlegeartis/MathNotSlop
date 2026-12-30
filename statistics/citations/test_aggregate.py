"""Narrow regression for the two Demaine et al. folding publications."""
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPORT = 'Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes'
ARTICLE = 'Enumerating Foldings and Unfoldings between Polygons and Polytopes'
DOI = '10.1007/s003730200005'


def author(display, surname, given):
    g = given.lower().split()
    return {'display': display, 'surname': surname, 'g': g,
            'initials': ''.join(x[0] for x in g), 'given': given, 'last': display.split()[-1]}


AUTHORS = [author('Erik Demaine', 'demaine', 'Erik'),
           author('Martin Demaine', 'demaine', 'Martin'),
           author('Anna Lubiw', 'lubiw', 'Anna'),
           author("Joseph O'Rourke", 'orourke', 'Joseph')]


def ref(note, title, year, arxiv, doi=(), kind='bibtex'):
    return {'note': note, 'key': 'folding', 'title': title, 'year': str(year),
            'authors': AUTHORS, 'arxiv': list(arxiv), 'doi': list(doi),
            'kind': kind, 'publication_type': 'unknown', 'raw': title}


class FoldingSources(unittest.TestCase):
    def test_corrected_triangle_and_separate_works(self):
        p = ROOT / 'results/geometry/equilateral-triangle-max-volume-fold'
        for name in ('body.tex', 'solution.md'):
            text = ' '.join((p / name).read_text().split())
            self.assertIn(REPORT, text)
            self.assertIn('cs/0007019', text)
            self.assertNotIn(ARTICLE, text)
            self.assertNotIn(DOI, text)
        records = [ref('equilateral-triangle-max-volume-fold', REPORT, 2000, ['cs/0007019'], kind='manual'),
                   ref('regular-hexagon-max-volume-fold', REPORT, 2000, ['cs/0007019']),
                   ref('alexandrov-flat-folding-characterization', ARTICLE, 2002, [], [DOI]),
                   ref('article-preprint-fixture', ARTICLE, 2001, ['cs/0107024'])]
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp); w = d / 'work'; o = d / 'output'; w.mkdir()
            (w / 'records.json').write_text(json.dumps(records))
            (w / 'manifest.json').write_text('{}')
            (w / 'unparsed.json').write_text('[]')
            (w / 'sections.json').write_text(json.dumps({'equilateral-triangle-max-volume-fold':'Geometry','regular-hexagon-max-volume-fold':'Geometry','alexandrov-flat-folding-characterization':'Topology','article-preprint-fixture':'Geometry'}))
            subprocess.run([sys.executable, str(HERE / 'aggregate.py'), '--workdir', str(w), '--output', str(o)], check=True, stdout=subprocess.DEVNULL)
            with (o / 'works.csv').open(encoding='utf-8-sig', newline='') as f:
                rows = {r['work_id']: r for r in csv.DictReader(f)}
            self.assertEqual(set(rows), {'arxiv:cs/0007019', 'doi:' + DOI})
            self.assertEqual(rows['arxiv:cs/0007019']['arxiv'], 'cs/0007019')
            self.assertEqual(rows['arxiv:cs/0007019']['doi'], '')
            self.assertEqual(rows['doi:' + DOI]['arxiv'], 'cs/0107024')
            self.assertEqual(rows['arxiv:cs/0007019']['citing_notes'], '2')
            self.assertEqual(rows['doi:' + DOI]['citing_notes'], '2')
            cross=json.loads((o / 'summary.json').read_text())['cross_section_reuse']
            self.assertEqual(cross['repeat_cited_work_records'],2)
            self.assertEqual(cross['repeat_work_records_across_two_or_more_sections'],1)
            self.assertEqual(cross['unmapped_citing_notes'],0)
            self.assertEqual(cross['top_examples'][0]['work_id'],'doi:'+DOI)


if __name__ == '__main__':
    unittest.main()
