# A closed space curve with no three collinear or four concyclic points (1958)

Note 684

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We prove that an explicit analytic unknotted space curve can avoid both collinear triples and concyclic quadruples, answering Greenspan's 1958 question as recorded by Croft, Falconer and Guy. The exclusion of concyclic quadruples follows from classical Carathéodory moment-curve geometry; we determine the exact parameter range in which the projected curve also avoids collinear triples.

[Greenspan's Problem 4774 (1958; bibliographic record)](https://doi.org/10.2307/2308900) · [Croft–Falconer–Guy (1991), Problem B2](https://doi.org/10.1007/978-1-4612-0963-8) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/9c8828c8a4126744487c5e261ff95531ff8808dc/results/geometry/greenspan-no-concyclic-quadruple/lean)

For $0<b<1$ let $a=\sqrt{1-b^2}$ and consider the curve
$$
G_b(t)=\frac{(a\cos t,a\sin t,b\sin 2t)}{1-b\cos 2t}.
$$
Every member is an analytic regular embedded circle ambient-isotopic to the standard circle. The exclusion of concyclic quadruples follows from classical Carathéodory moment-curve geometry ([1907, §5 p.111 Eq.36](https://doi.org/10.1007/BF01449883), [1911, §§11–12(a)](https://doi.org/10.1007/BF03014795)). The exact no-collinear-triple range in the family is $0<b\le1/3$. Thus $b=1/4$ answers the documented CFG B2 question negatively. The 1958 original page was not directly accessible; the adjacent parallelogram problem is not addressed.

The Lean formalization verifies the full theorem with no additional theorem hypotheses, including arbitrary selected points of the image, the exact threshold and explicit ambient isotopy. All fourteen modules were independently successfully replayed, seven axiom reports use only standard Lean axioms. The direct affine-moment proof replaces the previous inverse-plane calculation. Separate AI reviewers checked the source question, mathematical proof, prior results and formal correspondence; this is not human peer review.

[Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b4b65e271484645b935283778c0f7aefc63e776f/results/geometry/greenspan-no-concyclic-quadruple/note.pdf)
