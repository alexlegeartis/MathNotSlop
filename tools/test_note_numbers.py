"""Run with python3 -m unittest discover -s tools."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from note_numbers import registry


class NumberTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git('init', '-q', '-b', 'main')
        self.publish('first')
        seed = {'through': self.git('rev-parse', 'HEAD'), 'numbers': {'first': 1}}
        (self.root / 'note-numbers.json').write_text(json.dumps(seed))

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), '-c', 'user.name=Test',
            '-c', 'user.email=test@example.org', *args], text=True).strip()

    def publish(self, *names, aliases=None):
        (self.root / 'note-aliases.json').write_text(json.dumps(aliases or {}))
        (self.root / 'README.md').write_text(''.join(
            f'| Q | A | S | [Note](results/math/{name}/) |\n' for name in names))
        self.git('add', '.')
        self.git('commit', '-qm', 'Update catalogue')

    def test_append_only(self):
        self.publish('z', 'first', 'a')
        expected = {'first': 1, 'a': 2, 'z': 3}
        for _ in range(3):
            self.assertEqual(registry(self.root), expected)
        self.publish('first', 'z')
        self.publish('first', 'b', 'early', aliases={'z': 'early'})
        self.assertEqual(registry(self.root), {'first': 1, 'a': 2, 'early': 3, 'b': 4})
        self.git('update-ref', 'refs/remotes/origin/main', 'HEAD')
        self.git('switch', '-qc', 'draft')
        self.publish('first', 'b', 'early', 'draft', aliases={'z': 'early'})
        self.assertNotIn('draft', registry(self.root))

    def test_duplicate_number(self):
        path = self.root / 'note-numbers.json'
        seed = json.loads(path.read_text())
        seed['numbers']['other'] = 1
        path.write_text(json.dumps(seed))
        with self.assertRaises(ValueError):
            registry(self.root)


if __name__ == '__main__':
    unittest.main()
