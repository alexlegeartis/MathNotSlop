"""Check the rendered volume, including links, physical pages and local citations."""
import collections
import json
from pathlib import Path
import re
import sys

import fitz


def appendix_outline(toc):
    """Separate the appendix bookmarks from any nested sections of a local article."""
    marks = [i for i, (level, title, _) in enumerate(toc) if level == 1 and title == 'Contents']
    if len(marks) != 1:
        raise ValueError('Expected exactly one top-level Contents bookmark')
    pos = marks[0]
    return toc[pos][2], toc[pos+1:]


def validate(directory):
    records = json.loads((directory / 'manifest.json').read_text())
    log = (directory / 'main.log').read_text(errors='replace')
    errors = []
    for line in log.splitlines():
        if re.search(r'^!|Overfull \\[hv]box|destination with the same|undefined (references|citations)|'
                     r'Missing character|multiply defined|Rerun to get|Token not allowed in a PDF string|'
                     r'Table widths have changed|has been referenced but does not exist', line):
            errors.append(line)
    ids = [row['number'] for row in records]
    areas = list(dict.fromkeys(r['area'] for r in records))
    if len(set(ids)) != len(ids) or ids != [r['number'] for r in sorted(
            records, key=lambda x: (areas.index(x['area']), x['number']))]:
        errors.append('Duplicate or unordered notes')
    targets = {int(n): int(p) for n, p in re.findall(r'SLOP-NOTE (\d+) PAGE (\d+)', log)}
    if list(targets) != ids or list(targets.values()) != sorted(set(targets.values())):
        errors.append('Note starts differ from manifest')
    first = {targets[r['number']]: r for r in records}
    expected_areas = {}
    for r in records:
        expected_areas.setdefault(r['area'], targets[r['number']])
    index = []
    links = collections.Counter()
    gaps = {}
    with fitz.open(directory / 'main.pdf') as doc:
        toc = doc.get_toc()
        pages = len(doc)
        contents, appendix = appendix_outline(toc)
        first_note = min(first)
        if not 1 < contents < first_note:
            errors.append('Contents must precede the appendix')
        last = toc[-1][2]
        outlines = [(int(title.split('.')[0].split()[1]), page) for level, title, page in appendix if level == 3]
        if outlines != list(targets.items()):
            errors.append('Bookmark destinations differ from actual note starts')
        if [(title[3:], page) for level, title, page in appendix if level == 2] != list(expected_areas.items()):
            errors.append('Incorrect area bookmarks')
        if toc[-1][1] != 'Numerical index':
            errors.append('Index bookmark missing')
        for r, next_page in zip(records, list(targets.values())[1:] + [last]):
            r["start_page"] = targets[r["number"]]
            r["end_page"] = next_page - 1
        row = None
        for p in doc:
            page = p.number + 1
            if page in first:
                row = first[page]
            words = p.get_text('words')
            if page > 1:
                footer = [w for w in words if w[4] == str(page) and w[1] > p.rect.height - 60
                          and abs((w[0]+w[2])/2-p.rect.width/2) < 4]
                if len(footer) != 1:
                    errors.append(f'p{page}: wrong folio')
                else:
                    body = [w[3] for w in words if 65 < w[1] < footer[0][1] - 1]
                    if body:
                        gap = footer[0][1] - max(body)
                        gaps[page] = round(gap, 2)
                        if gap < 12:
                            errors.append(f'p{page}: only {gap:.1f} pt above footer')
                    elif not p.get_images():
                        errors.append(f'p{page}: no body text')
            if row and page < last:
                head = ' '.join(w[4] for w in words if w[1] < 63)
                if not head.endswith(f"Note {row['number']}"):
                    errors.append(f'p{page}: wrong running head {head!r}')
            uri = set()
            for link in p.get_links():
                dest = link.get('nameddest', '')
                target = link.get('page', -1) + 1
                if link['kind'] == fitz.LINK_URI:
                    uri.add(link['uri'])
                    links['url'] += 1
                    continue
                links['internal'] += 1
                if target < 1 or target > pages:
                    errors.append(f'p{page}: unresolved link {dest} {link.get("file","")}')
                if dest.startswith('note.'):
                    n = int(dest.split('.')[1])
                    if page < contents:
                        if target != targets.get(n):
                            errors.append(f'p{page}: wrong article reference to note {n}')
                        continue
                    index.append(n)
                    rect = link['from']
                    values = [w[4] for w in words if rect.contains(fitz.Point((w[0]+w[2])/2, (w[1]+w[3])/2))]
                    if target != targets[n] or values != [str(n), str(target)]:
                        errors.append(f'p{page}: wrong index link {n}, printed {values}, goes to {target}')
                elif dest.startswith('area.'):
                    if target != list(expected_areas.values())[ord(dest[-1]) - ord('A')]:
                        errors.append(f'p{page}: area target {dest}')
                elif dest == 'numbers' and target != last:
                    errors.append(f'p{page}: wrong index target')
                elif dest == 'contents' and target != contents:
                    errors.append(f'p{page}: wrong contents target')
                elif row and page < last and target in range(first_note, last):
                    if not (targets[row['number']] <= target < row['end_page'] + 1):
                        errors.append(f'p{page}: link crosses notes to p{target}: {dest}')
            if page in first and 'https://mathnotslop.github.io/notes/' + row['slug'] + '/' not in uri:
                errors.append(f'p{page}: note title link missing')
        if index != sorted(ids):
            errors.append('Numerical index incomplete or unordered')
    return dict(pages=pages, notes=len(ids), areas=areas, outline_entries=len(toc),
                contents_page=contents, index_entries=len(index), links=dict(links),
                minimum_footer_gap_pt=min(gaps.values()),
                errors=errors, contents=records)


if __name__ == '__main__':
    report = validate(Path(sys.argv[1]))
    print(len(report['errors']), 'issues')
    print({k:v if k != 'errors' else v[:12] for k,v in report.items() if k != "contents"})
    sys.exit(bool(report['errors']))
