"""Read the frozen registry and replay subsequent main catalogue additions."""
import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = re.compile(
    r'\]\((?:https://github\.com/alexlegeartis/(?:MathNotSlop|OpenSmallProblems)/'
    r'(?:tree|blob)/[^/]+/)?results/[a-z0-9-]+/([A-Za-z0-9-]+)/?\)'
)


def registry(root=ROOT):
    seed = json.loads((root / 'note-numbers.json').read_text(encoding='utf-8'))
    aliases = json.loads((root / 'note-aliases.json').read_text(encoding='utf-8'))
    numbers = {aliases.get(k, k): n for k, n in seed['numbers'].items()}
    if (len(numbers) != len(seed['numbers']) or any(type(n) is not int for n in numbers.values())
            or sorted(numbers.values()) != list(range(1, len(numbers) + 1))):
        raise ValueError('Invalid or merged SLOP numbers')
    anchor = seed['through']
    if not (root / '.git').exists():
        return numbers

    def git(*args):
        return subprocess.check_output(['git', '-C', str(root), *args], text=True).strip()

    # A draft on a topic branch must not acquire a provisional PDF number.
    refs = git('for-each-ref', '--format=%(refname)', 'refs/remotes/origin/main')
    head = git('merge-base', 'HEAD', refs) if refs else git('rev-parse', 'HEAD')
    if anchor not in git('rev-list', '--first-parent', head).splitlines():
        raise ValueError('Need full main history including the note registry snapshot')
    changes = git('log', '--first-parent', '--reverse', '--format=@@@%H',
                  '-U0', anchor + '..' + head, '--', 'README.md')
    for patch in changes.split('@@@'):
        # Sort the names in that commit before resolving any later rename.
        batch = {match[1] for row in patch.splitlines()
                 if row.startswith(('+|', '+- ')) and (match := PACKAGE.search(row))}
        for name in sorted(batch):
            numbers.setdefault(aliases.get(name, name), len(numbers) + 1)
    return numbers


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('slug', nargs='?', help='look up one note instead of listing all')
    args = parser.parse_args()
    mapping = registry()
    if args.slug and args.slug not in mapping:
        parser.exit(1, f'No published number for {args.slug}\n')
    print(mapping[args.slug] if args.slug else json.dumps(mapping, indent=2))
