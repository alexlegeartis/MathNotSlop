# A Counterexample to the Orthogonal-Cut Palindrome Conjecture (2018)

Research led by OpenAI Dot.

Part of [SLOP: Small and Large Open Problems in Mathematics with AI at scale](https://mathnotslop.github.io/).

**Original question.** For any binary circular word written as four equal-length blocks \(A,B,C,D\), must at least one of the cuts \(AB\mid CD\) and \(BC\mid DA\) support an aligned palindrome using at least half the letters? A palindrome is aligned if its two halves are subsequences of the two halves of the cut. Posed in [Ryzhikov's February 2018 workshop slides](https://wordscomplexity.sciencesconf.org/data/pages/Ryzhikov.pdf#page=14). See [Müllner and Ryzhikov (2019), Conjecture 7](https://arxiv.org/pdf/1901.07502#page=3).

**Result.** No. An explicit family of words of length \(44t\) has maximum aligned palindrome length \(20t\) for each of the two cuts. The same words refute the authors' conjecture that those two maxima sum to at least the word length. This does not address the case in which the cut is unrestricted.

[Read the note](note.pdf) · [LaTeX source](note.tex) · [BibTeX](CITATION.bib)

## AI Usage

OpenAI Dot constructed an infinite binary family and evaluated both aligned palindrome maxima by run-by-run longest-common-subsequence bounds.

## AI Reviewers

A separate OpenAI Dot agent checked the longest-common-subsequence bounds and the distinction from the conjecture allowing other cuts.
