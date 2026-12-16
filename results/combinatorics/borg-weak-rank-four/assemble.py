from pathlib import Path
import re
root=Path('.')
cases=sorted(Path('appendices').glob('[A-E]*.md'))
main=Path('00-manuscript.md').read_text()
s=main.split('## Abstract\n\n')[1]
abstract,body=s.split('\n\n## 1. Statement',1)
body='## 1. Statement'+body
body=re.sub(r'^\*\*Theorem 1\.\*\* (.+)$',lambda m:'\\begin{theorem}\n'+m[1]+'\n\\end{theorem}',body,flags=re.M)
body=re.sub(r'^\*\*Lemma 2\.(\d+) \((.+?)\)\.\*\* (.+)$',lambda m:'\\begin{namedlemma}{2.'+m[1]+'}{'+m[2]+'}\n'+m[3]+'\n\\end{namedlemma}',body,flags=re.M) if False else body
for f in cases:
    s=f.read_text()
    body+='\n\n\\clearpage\n\n'+re.sub(r'^(#{1,5}) ',r'\1# ',s,flags=re.M)+'\n'
body+='\n\n## Appendix F. Exact verification\n\nNine standalone scripts and their mathematical specifications are in the [source package](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/borg-weak-rank-four). Run `sh verify_all.sh` from the package directory with Node.js installed. The scripts use exact modular, integer or rational arithmetic.\n'
Path('body.md').write_text(body)
Path('abstract.tex').write_text(abstract+'\n')
n=0
scripts=[]
for f in sorted(Path('appendices').glob('F*.md')):
    for label, name, code in re.findall(r'^### (F\.[\da-z]+)\. ([^\n]+)\n\n```javascript\n(.*?)^```',f.read_text(),re.M|re.S):
        path=Path('verify')/(label.lower().replace('.','')+'.js')
        path.write_text(code)
        scripts.append((str(path),name))
        n+=1
assert n==9,n
Path('verify_all.sh').write_text('#!/bin/sh\nset -eu\ncd "$(dirname "$0")"\n'+''.join(f'printf "%s\\n" "{name}"\nnode "{p}"\n' for p,name in scripts))
