# Complete Graphs Maximize Antivoter Variance (1994)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

[Full proof](proof.md) · [PDF](note.pdf) · [LaTeX source](note.tex) · [References](refs.bib) · [Cite this note](CITATION.bib)

## Original question

> The open problem is to show that \(\mathrm{var}\ S\) is in fact maximized on the complete graph.

[Aldous and Fill, §14.4.1, after Proposition 14.22](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch14.S4.html), Chapter 14 dated 1994. Here \(S\) is the sum of the stationary spins of the antivoter model on a connected regular graph.

## Result

The exact maximum is \(n(n-2)/(2n-3)\) on \(n\) vertices, attained only on the complete graph. The same bound with unique equality holds for all symmetric irreducible loopless transition matrices. The proof combines the stationary covariance equation with a vertexwise bound on an inverse matrix. The variance of the number of positive spins is one quarter of the variance of \(S\).

## AI Usage

OpenAI Dot derived the covariance and inverse-diagonal argument, including the weighted extension and equality case.

## AI Reviewers

A separate OpenAI Dot agent checked the scope, covariance and trace identities, and the bipartite and equality arguments.
