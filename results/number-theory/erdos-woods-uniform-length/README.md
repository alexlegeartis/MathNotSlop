# The Erdős–Woods conjecture: 72 consecutive terms (1981)

Posted by Alexey Kravatskiy · 16 December 2026. Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

**Alternative proof via reduction.** The [20-term note](https://mathnotslop.github.io/notes/erdos-woods-twenty-terms/) gives a stronger bound for the same uniform existence question. This note gives a different proof with a weaker constant.
A block of 72 consecutive positive integers is uniquely determined by its ordered prime supports. The arithmetic input is [OpenAI’s explicit spectral estimate for simple prime factors, Theorem 1.2(ii)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L246-L268). This settles the existence of an absolute length asked in Woods’s 1981 thesis; [the proposed length 3, Erdős #850](https://www.erdosproblems.com/850), is not addressed. There is no Lean formalization.

- [Proof](solution.md)
- [PDF](note.pdf) and [TeX source](note.tex)
- [Exact integer check](verify.js), replay with `node verify.js`

The check concerns only fixed constants, not any enumeration of block starts.

The result also answers Robinson's definability question over the natural numbers via [Woods's equivalence, §4.7](https://www.e-periodica.ch/cntmng?pid=ens-001%3A1989%3A35%3A%3A81#page=5).
