# Counterexamples to the Block Numerical-Range Boundary Equivalence (2007)

## Original question

Markus Wagenhofer, [*Block Numerical Ranges*](https://webdoc.sub.gwdg.de/ebook/dissts/Bremen/Wagenhofer2007.pdf#page=30), Universität Bremen dissertation (2007), §1.5, p. 26, Open Question; exactly repeated by Agnes Radl, Christiane Tretter and Markus Wagenhofer, [*The block numerical range of analytic operator functions*](https://doi.org/10.7153/oam-08-51), Operators and Matrices 8(4) (2014), p. 910, Remark 4.4.

Is \(z\in\partial W_{\mathcal H}(A)\) equivalent to \(0\in\partial D_{\mathcal H}(A-zI)\)?

## Result

Both implications fail for every fixed number \(n\ge2\) of orthogonal blocks, even for invertible finite-dimensional matrices. Two explicit matrices on \(\mathbb C^3\oplus\mathbb C^3\) suffice. For the first matrix the block numerical range is a right-half triangle with the origin on its boundary, while the determinant set contains a disk around it. For the second, the determinant set is \([-1,0]\), while the block numerical range contains a centered equilateral triangle. Identity padding preserves both counterexamples for all \(n\ge2\). The one-block equivalence remains true.

## Scope and related work

Both original formulas concern bounded ordinary operators, not the nonlinear polynomial counterexample known from Wagenhofer's Remark 2.15 and [Maroulas–Psarrakos (1997)](https://doi.org/10.1016/S0024-3795(97)80044-4). The prior block-diagonal union and membership/closure-membership results are credited. Later related topological results of [Radl–Wolff (2020)](https://doi.org/10.7153/oam-2020-14-62) address a different question. One historical yes/no problem (including the exact 2014 reprise), no absolute novelty claim.

## Files

- `note.tex`: manuscript.
- `refs.bib`: bibliography.
- `proof.md`: readable mathematical proof.

## AI Usage and Reviewers

OpenAI Dot developed and wrote the proof. A separate OpenAI Dot researcher independently audited both examples, their all-block extension, exact primary sources and scoped priority. No formal proof-assistant verification claimed.
