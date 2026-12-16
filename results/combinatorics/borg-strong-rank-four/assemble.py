from pathlib import Path
import re
main=Path('00-manuscript.md').read_text()
s=main.split('## Abstract\n\n',1)[1]
abstract,body=s.split('\n\n## 1. Statement',1)
body='# Statement'+body
body=re.sub(r'^## \d+\. ', '# ', body,flags=re.M)
body=re.sub(r'^## References$',lambda m:r'\section*{References}',body,flags=re.M)
body=re.sub(r'^\*\*Theorem 1\.\*\* (.+)$',lambda m:'\\begin{theorem}\n'+m[1]+'\n\\end{theorem}',body,flags=re.M)
body=re.sub(r'^\*\*Lemma 2\.\d+ \((.+?)\)\.\*\* (.+)$',lambda m:'\\begin{lemma}['+m[1]+']\n'+m[2]+'\n\\end{lemma}',body,flags=re.M)
body+='\n\n\\appendix\n'
for f in sorted(Path('.').glob('[A-F]-*.md')):
    s=re.sub(r'^# Appendix [A-F]\. ','# ',f.read_text(),count=1,flags=re.M)
    body+='\n\n\\clearpage\n\n'+s+'\n'
body+=r"""

\clearpage

# Exact certificates

The four scripts and their mathematical specifications are in the
[accompanying source](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/borg-strong-rank-four).
Run \texttt{sh verify\_all.sh} with Node.js.
Appendix C uses the two incidence checks, Appendix D uses the calculation on 167 traces with maximal-core charges,
and Appendix E uses the integer feasibility check.

"""
Path('body.md').write_text(body)
Path('abstract.tex').write_text(abstract+'\n')
