# Extremes of pattern expectancy can fail and reverse (2010)

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[PDF](note.pdf) · [Proof](proof.md) · [LaTeX](note.tex) · [Verifier](verify.py) · [Citation](CITATION.bib)

For [Cooper's Questions 2 and 3](https://www.dwest.web.illinois.edu/regs/pattperm.html),
we give a family in which \(321\) is uniquely most frequent on average
but \(123\) is not least frequent, and examples in which strict
expectancy comparisons reverse. The earliest possible failure is
between host sizes six and seven. The analytic first result needs
no computation. The finite counts and minimality assertion replay
with `python3 verify.py` from the note directory. It uses only the Python standard library;
run without optimization.

Questions 1 and 4 are not addressed.
