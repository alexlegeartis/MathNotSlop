# Collinearity and unique even representations in the Moser–de Bruijn sequence (2008)

Status: Proof. Two explicit questions of Vladimir Shevelev in [arXiv:0811.0290v1, Q3/Q4, pp. 7/9](https://arxiv.org/abs/0811.0290v1), repeated in [v5, Q2/Q3, pp. 11/13](https://arxiv.org/abs/0811.0290v5). The first answer uses the intended weighted decomposition from Theorem 3 and v1 equations (16)–(17), since the displayed prose definition omits a factor 2. The second uses unordered pairs of numerical values, as confirmed by the examples.

The exact collinearity count is \(\psi(n)=(n-1)/2-u-v\), where \(u,v\) are the binary coordinates obtained by deinterleaving the digits of \((n-3)/2\). The normalized deficit has sharp lower and upper limits 1/2 and 3/2. For the union of the two sequences, the uniquely represented numbers have density 1/2 in the positive integers (relative density 1 among the evens), with exactly \((5/3)3^b-F_{2b+1}-2\) exceptions in the corresponding base-four block.

The underlying unique cross representation is classical: Raikov–Stöhr (1937), Moser (1962), de Bruijn (1964), and Schmitt's description (2005) are credited. The proof counts unrestricted pairs in the union, not the previously known unique cross pairs. Both formulae agree with the source examples, including all 18 collinearity values; the second agrees with the first 50 [OEIS A145866](https://oeis.org/A145866) values. The source's list of unique even integers is non-exhaustive.

AI Usage: OpenAI Dot developed the proofs, source and sample checks.
AI Reviewers: A separate OpenAI Dot reviewer independently checked both proofs and exact primary scope, all 18 and 50 sample values, and targeted priority; PASS with standard search coverage limitations. No Lean or human certification is claimed. No other question or prize is claimed.

[LaTeX source](note.tex) · [Proof](proof.md) · [References](refs.bib).
