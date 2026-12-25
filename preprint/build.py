#!/usr/bin/env python3
"""Assemble the SLOP mathematical appendix from a full checkout of the notes."""
import argparse
import collections
import concurrent.futures
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'tools'))
from note_numbers import PACKAGE, registry
from build_note import run_bibtex
from validate import validate

BEGIN = r'\begin{document}'
END = r'\end{document}'
THM = re.compile(r'\\newtheorem(\*?)\{(\w+)\}(?:\[(\w+)\])?\{([^{}]+)\}(?:\[(\w+)\])?')
CITE = re.compile(r'(\\(?:no)?cite\s*(?:\[[^\]]*\]\s*)?\{)([^{}]+)\}')
BIB = re.compile(r'\\bibliography\{([^}]+)\}')
STYLE = re.compile(r'\\bibliographystyle\{([^}]+)\}')
REFTAG = re.compile(r'(\\(?:label|ref|eqref|pageref|bibitem)\s*(?:\[[^\]]*\]\s*)?\{)([^{}]+)\}')
FIELD = re.compile(r'\\(title|author|date|slopcredit|dedicatory|thanks|keywords|subjclass|address|releaseinfo)\s*(?:\[[^\]]*\]\s*)?\{')
DECL = re.compile(r'\\(newcommand|DeclareMathOperator|newenvironment|definecolor|DeclareUnicodeCharacter)\*?\s*\{')
HIST = json.loads((HERE / 'edition.json').read_text())['historical']


def git(*args):
    return sp.check_output(['git', '-C', ROOT, *args], text=True).strip()


def catalogue():
    numbers = registry()
    rows = {}
    area = None
    for line in (ROOT / 'README.md').read_text().splitlines():
        if line.startswith('### '):
            area = line[4:].strip()
        match = PACKAGE.search(line)
        if not match:
            continue
        slug = match[1]
        number = numbers[slug]
        folder = ROOT / re.search(r'results/[^/]+/[^/)]+', match[0])[0]
        if not area or folder.name != slug or number in rows:
            raise ValueError(f'Check catalogue entry {slug}')
        paths = sorted(folder.glob('*.pdf'))
        pdf = next((p for p in (folder/'through156.pdf', folder/'note.pdf') if p.exists()), paths[0])
        src = pdf.with_suffix('.tex')
        override = HIST.get(str(number))
        if override:
            if slug != override['slug']:
                raise ValueError(f'Wrong historical slug for {number}')
            tex = git('show', override['commit'] + ':' + override['path'])
        else:
            tex = src.read_text()
        rows[number] = (area, src, tex)
    if not rows:
        raise ValueError('Empty catalogue')
    if len(rows) != len(set(PACKAGE.findall((ROOT / 'README.md').read_text()))):
        raise ValueError('Not all listed notes were loaded')
    return rows


def sample(rows):
    # Include the extremes and rare input formats, then spread the rest across areas.
    chosen = {1, 2, 11, 32, 42, 110, 127, 190, 211, 216, 219, 226, 240,
              247, 269, 288, 341, 402, 1438, max(rows)} & rows.keys()
    for area in dict.fromkeys(r[0] for r in rows.values()):
        chosen.add(next(n for n, r in rows.items() if r[0] == area))
    for token in [r'\begin{tikzpicture}', r'\begin{longtable}', r'\appendix',
                  r'\bibliographystyle{alpha}', r'\bibliographystyle{unsrt}']:
        chosen.update([n for n, (_, _, tex) in rows.items() if token in tex][:2])
    others = sorted(rows.keys() - chosen)
    count = min(50 - len(chosen), len(others))
    chosen.update(others[i * len(others) // count] for i in range(count))
    return {n: row for n, row in rows.items() if n in chosen}


def brace_end(s, pos):
    """Position just after the matching closing brace of an argument."""
    depth = 1
    for m in re.finditer(r'\\.|\{|\}|%[^\n]*', s[pos:]):
        if m[0] == '{':
            depth += 1
        elif m[0] == '}':
            depth -= 1
            if depth == 0:
                return pos + m.end()
    raise ValueError('Unclosed argument ' + s[pos:pos+60])


def metadata(s):
    fields = collections.defaultdict(list)
    end = 0
    for m in FIELD.finditer(s):
        if m.start() < end:
            continue
        end = brace_end(s, m.end())
        fields[m[1]].append(s[m.end():end-1].strip())
    return fields


def declarations(pre, common):
    local = []
    end = 0
    for m in DECL.finditer(pre):
        if m.start() < end:
            continue
        end = brace_end(pre, m.end())
        for _ in range(2 if m[1] in ('newenvironment','definecolor') else 1):
            arg = re.match(r'\s*(?:\[[^\]]*\]\s*)*\{', pre[end:])
            if not arg:
                raise ValueError('Unsupported declaration ' + pre[m.start():end+60])
            end = brace_end(pre, end + arg.end())
        declaration = pre[m.start():end]
        if m[1] == 'DeclareUnicodeCharacter':
            common[declaration] = None
        elif m[1] == 'DeclareMathOperator':
            local.append(declaration.replace(r'\DeclareMathOperator', r'\BookOperator'))
        else:
            local.append(declaration)
    return local


def theorems(pre, body, common):
    # amsthm allocates global counters, so share each distinct declaration and
    # reset its counters on entering a note. Keep the original display numbers.
    names = {}
    local = []
    for m in THM.finditer(pre):
        star, name, shared, title, within = m.groups()
        style = re.findall(r'\\theoremstyle\{(\w+)\}', pre[:m.start()])
        key = 'bk' + name + (shared or '') + (within or '') + ('star' if star else '') + (style or ['plain'])[-1]
        names[name] = key
        share = '[' + names[shared] + ']' if shared else ''
        spec = (r'\theoremstyle{' + (style or ['plain'])[-1] + r'}\newtheorem' + star
                + '{' + key + '}' + share + '{' + title + '}' + ('[' + within + ']' if within else ''))
        common[spec] = None
        if not star and not shared:
            local.append(r'\setcounter{' + key + '}{0}')
        body = re.sub(r'(\\(?:begin|end)\s*\{)' + name + r'\}', r'\g<1>' + key + '}', body)
    if r'\renewcommand{\thetheorem}{\Alph{theorem}}' in pre:
        key = names['theorem']
        local.append(r'\renewcommand{\the' + key + r'}{\Alph{' + key + '}}')
    return local, body


def resource(path, directory):
    path = (directory / path).resolve()
    if not path.is_relative_to(directory.resolve()) or not path.is_file():
        raise ValueError(f'Invalid local input: {path}')
    return path


def expand(tex, directory, n, dst, tmp):
    if directory.name == 'borg-weak-rank-four':
        # Reproduce the note's own Markdown assembly in a disposable copy.
        target = tmp / 'borg'
        shutil.copytree(directory, target)
        sp.run([sys.executable, 'assemble.py'], cwd=target, check=True)
        body = sp.check_output(['pandoc', '--no-highlight',
            '--from=markdown+tex_math_single_backslash+autolink_bare_uris',
            '--to=latex', 'body.md'], cwd=target, text=True)
        body = re.sub(r'\\([A-Z])(?![a-zA-Z])', lambda m: r'\ensuremath{\setminus}' + m[1], body)
        (target / 'body.tex').write_text(body)
        directory = target

    def include(m):
        return resource(m[1], directory).read_text().rstrip() + '\n'

    def graphic(m):
        f = resource(m[2], directory)
        name = f'fig{n}-{f.name}'
        shutil.copyfile(f, dst / name)
        return m[1] + name + '}'

    for _ in range(8):
        if r'\input{' not in tex:
            break
        tex = re.sub(r'\\input\{([^}]+)\}', include, tex)
    if r'\input{' in tex:
        raise ValueError(f'Recursive input in note {n}')
    return re.sub(r'(\\includegraphics(?:\[[^\]]*\])?\{)([^}]+)\}', graphic, tex)


def bibliography(n, directory, s, temp):
    database = BIB.search(s)
    if not database:
        return s, []
    style = STYLE.search(s)
    if not style or len(BIB.findall(s)) != 1:
        raise ValueError(f'Unsupported bibliography in note {n}')
    bibdir = temp / str(n)
    bibdir.mkdir()
    aux = bibdir / 'note.aux'
    citations = [r'\citation{' + re.sub(r'\s+', '', key) + '}' for _, key in CITE.findall(s)]
    aux.write_text('\n'.join([r'\relax', *citations, r'\bibstyle{' + style[1] + '}',
                             r'\bibdata{' + database[1] + '}', '']))
    run_bibtex(aux, directory, os.environ)
    bbl = aux.with_suffix('.bbl').read_text()
    warnings = re.findall(r'^Warning--(.+)', aux.with_suffix('.blg').read_text(errors='replace'), re.M)
    return BIB.sub(lambda _: bbl, STYLE.sub('', s)), warnings


def portable_links(tex, folder, sha):
    def rewrite(m):
        kind, path = m.groups()
        if path.startswith(('https://', 'http://', 'mailto:')):
            return m[0]
        target = resource(path, folder).relative_to(ROOT)
        url = f'https://github.com/alexlegeartis/MathNotSlop/blob/{sha}/{target}'
        if kind == 'url':
            return r'\href{' + url + r'}{\nolinkurl{' + path + '}}'
        return r'\href{' + url + '}'
    return re.sub(r'\\(href|url)\{([^{}]+)\}', rewrite, tex)


def prefix(s, n):
    def replace(m):
        keys = ','.join(f'n{n}-{key.strip()}' if key.strip() != '*' else '*'
                        for key in m[2].split(','))
        return m[1] + keys + '}'
    return REFTAG.sub(replace, CITE.sub(replace, s))


def note(n, s, slug, common):
    pre, body = s.split(BEGIN)
    body, _ = body.split(END)
    before, after = body.split(r'\maketitle')
    pre += '\n' + before
    abstract = re.search(r'\\begin\{abstract\}.*?\\end\{abstract\}', before, re.S)
    body = (abstract[0] if abstract else '') + '\n' + after
    # Page breaks must be decided by the volume's own text area.
    body = re.sub(r'\\(?:enlargethispage\*?\{[^{}]+\}|vspace\{-\d[\d.]*em\})', '', body)
    if n == 701:
        # The long vector formula overflows a line in the book's type size.
        body = re.sub(r'\\\((q_0\(t\)=t\^\{-1/2\}.*?)\\\),', r'\\[\1,\\]', body)
    fields = metadata(pre)
    title, = fields['title']
    author = r'\\'.join(fields['author'])
    if not author and n == 353:
        author = 'Posted by Alexey Kravatskiy'
    if not author and n != 801:
        raise ValueError(f'Missing author in note {n}')
    date = (fields['releaseinfo'] or fields['date'] or [''])[0]
    credit = r'\\'.join(fields['slopcredit'] + fields['dedicatory'])
    defs = declarations(pre, common)
    thm, body = theorems(pre, body, common)
    defs += thm
    defs += re.findall(r'\\setcounter\{secnumdepth\}\{[^}]+\}', pre)
    if 'parskip' in pre and r'\usepackage{parskip}' in pre:
        defs.append(r'\setlength{\parskip}{.45em}\setlength{\parindent}{0pt}')
    titleblock = r'\BookTitle' + ''.join('{' + x + '}' for x in [slug, title, author, credit, date])
    extras = fields['thanks'] + fields['address']
    if fields['subjclass']:
        extras.append('MSC. ' + fields['subjclass'][0])
    if fields['keywords']:
        extras.append('Keywords. ' + fields['keywords'][0])
    if extras:
        titleblock += '\n' + r'{\small\noindent ' + r'\par\noindent '.join(extras) + r'\par}\medskip'
    if str(n) in HIST:
        titleblock += '\n' + (HERE / 'sections' / HIST[str(n)]['preface']).read_text()
    content = prefix('\n'.join([titleblock, body]), n)
    # PDF outlines are text. Preserve TeX notation for indices in math titles.
    mark = re.sub(r'\\\\(?:\[[^]]+\])?', ' ', title)
    mark = re.sub(r'\\(?:[()]|large\b|normalsize\b|textnormal\b|mathrm\b|text\b|!)|\$', '', mark)
    mark = re.sub(r'(?<!\\)\^', lambda _: r'\textasciicircum{}', mark.replace('_', r'\_'))
    mark = re.sub(r'\\(sigma|delta|phi|ell|infty|cdots)\b', r'\1', mark)
    mark = ' '.join(mark.split())
    return '\n'.join([r'\BookStart{' + str(n) + '}', *defs,
                      r'\bookmark[dest=note.' + str(n) + ',level=2]{Note ' + str(n) + '. ' + mark + '}',
                      content, r'\BookEnd', '']), title


def generate(rows, dst, tmp, sha):
    for name in ['main.tex', 'slopbook.sty', 'sections/front.tex', 'sections/contents.tex']:
        shutil.copyfile(HERE / name, dst / Path(name).name)
    common = {}
    areas = collections.defaultdict(list)
    records = []
    for n, (area, _, _) in rows.items():
        areas[area].append(n)
    sections, toc = [r'\bookmark[dest=area.A,level=0]{Mathematical notes}'], []
    def prepare(n):
        _, src, tex = rows[n]
        expanded = expand(tex, src.parent, n, dst, tmp)
        linked = portable_links(expanded, src.parent, HIST.get(str(n), {}).get('commit', sha))
        return bibliography(n, src.parent, linked, tmp)
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        prepared = {n: pool.submit(prepare, n) for n in rows}
        for i, (area, group) in enumerate(areas.items()):
            letter = chr(ord('A') + i)
            toc.append(r'\BookRow{area.' + letter + '}{' + letter + '}{' + area + '}')
            sections.append(r'\input{area-' + letter + '}')
            chapter = [r'\renewcommand{\BookArea}{' + letter + r'\enspace ' + area + '}',
                         r'\hypertarget{area.' + letter + r'}{}\label{area.' + letter + '}',
                         r'\bookmark[dest=area.' + letter + ',level=1]{' + letter + '. ' + area + '}']
            for n in sorted(group):
                slug = rows[n][1].parent.name
                try:
                    tex, warnings = prepared[n].result()
                    article, title = note(n, tex, slug, common)
                except Exception as exc:
                    raise ValueError(f'Note {n} ({slug}): {exc}') from exc
                chapter.append(article)
                records.append(dict(number=n, area=area, slug=slug, title=title,
                                    source=str(rows[n][1].relative_to(ROOT)),
                                    bibtex_warnings=warnings,
                                    commit=HIST.get(str(n), {}).get('commit', sha)))
            (dst / f'area-{letter}.tex').write_text('\n'.join(chapter) + '\n')
    settings = [r'\newcommand{\BookCount}{' + str(len(rows)) + '}',
                r'\newcommand{\BookSnapshot}{\href{https://github.com/alexlegeartis/MathNotSlop/commit/' + sha + r'}{\texttt{' + sha[:12] + '}}}',
                r'\newcommand{\BookDate}{' + git('show','-s','--format=%cs',sha) + '}', *common]
    index = [r'\renewcommand{\BookArea}{Numerical index}',
             r'\hypertarget{numbers}{}\label{numbers}\bookmark[dest=numbers,level=0]{Numerical index}']
    ids = sorted(rows)
    for start in range(0, len(ids), 216):
        chunk = ids[start:start+216]
        index.append(r'\section*{Numerical index\hfill ' + str(chunk[0]) + '--' + str(chunk[-1]) + '}')
        index.append(r'\noindent\small' + 6 * r'\BookColumn{}' + r'\par\smallskip\hrule\medskip')
        for k in range(0, len(chunk), 6):
            index.append(r'\noindent' + ''.join(r'\BookCell{' + str(n) + '}' for n in chunk[k:k+6]) + r'\par\smallskip')
        index.append(r'\clearpage')
    for name, lines in [('areas',toc), ('notes',sections), ('numbers',index), ('settings',settings)]:
        (dst / (name + '.tex')).write_text('\n'.join(lines) + '\n')
    return records


def compile_volume(work):
    for iteration in range(1, 5):
        result = sp.run(['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
                         '-halt-on-error', 'main.tex'], cwd=work, stdout=sp.PIPE, stderr=sp.STDOUT)
        output = result.stdout.decode(errors='replace')
        if result.returncode:
            raise RuntimeError(output[-1600:])
        print(f'LaTeX pass {iteration} complete', flush=True)
        if iteration >= 2 and not re.search('Rerun to get|Table widths have changed', output):
            return iteration
    raise RuntimeError('LaTeX references failed to stabilize')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--article', type=Path, help='use a local TeX article instead of the preview title page')
    mode.add_argument('--sample', action='store_true', help='build 50 varied notes')
    args = parser.parse_args()
    if args.article and not args.article.is_file():
        parser.error(f'Article file not found: {args.article}')
    sha = git('rev-parse', 'HEAD')
    rows = catalogue()
    edition = 'full'
    if args.sample:
        rows = sample(rows)
        edition = 'sample'
    elif args.article:
        edition = 'draft'
    out = HERE / 'out' / edition
    out.mkdir(parents=True, exist_ok=True)
    name = 'SLOP' if edition == 'full' else f'SLOP-{edition}'
    with tempfile.TemporaryDirectory(dir=out) as temp:
        stage = Path(temp)
        work = stage / 'src'
        work.mkdir()
        records = generate(rows, work, stage, sha)
        if args.article:
            shutil.copyfile(args.article, work / 'front.tex')
        if git('rev-parse', 'HEAD') != sha:
            raise RuntimeError('HEAD changed during assembly')
        print(len(records), 'notes assembled at', sha, flush=True)
        # Capture only the inputs, before LaTeX creates any auxiliary files.
        archive = stage / f'{name}-arxiv.tar.gz'
        with tarfile.open(archive, 'w:gz') as package:
            for src in sorted(work.iterdir()):
                package.add(src, arcname=src.name)
        (work / 'manifest.json').write_text(json.dumps(records, indent=2))
        passes = compile_volume(work)
        report = validate(work)
        report.update(snapshot=sha, passes=passes, edition='article draft' if args.article else 'technical preview',
                      bibtex_warnings=sum(len(r['bibtex_warnings']) for r in records))
        dest = out / f'{name}-validation.json'
        if report['errors']:
            (out / 'failed-validation.json').write_text(json.dumps(report, indent=2))
            raise ValueError(f"Validation failed in {out}: {report['errors'][:5]}")
        pdf = out / f'{name}.pdf'
        (work / 'main.pdf').replace(pdf)
        archive.replace(out / archive.name)
        dest.write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
        print(f"{report['notes']} notes, {report['pages']} pages. Validated {pdf}")


if __name__ == '__main__':
    main()
