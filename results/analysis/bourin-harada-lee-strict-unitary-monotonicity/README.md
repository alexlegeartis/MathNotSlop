# Failure of unitary domination under smooth increasing functional calculus (2012)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Bourin, Harada and Lee (2012; print 2014), Conjecture 2.11, p. 30](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/223D29F61734BD21EA58FE540B333224/S0008439500007438a.pdf/subadditivity_inequalities_for_compact_operators.pdf#page=6) ask whether strict order between bounded Hermitian operators persists, up to unitary equivalence of the larger operator, under every continuous strictly increasing scalar function. Strict order means that the difference is positive and injective; it need not be bounded below by a positive constant.

## Result and scope

There exist positive trace-class operators $A,B$ with $B-A$ positive and injective, and a globally smooth strictly increasing function $h$ with $h(0)=0$, such that even the ordinary inequality fails for every unitary:

$$
h(A)\not\leq Uh(B)U^*.
$$

A scalar translation gives boundedly invertible inputs with the same failure. In the compact example, approximate comparison with an added $\varepsilon I$ remains possible for every $\varepsilon>0$.

The proof combines classical rank-one interlacing and the codimension-one compression determinant identity of [Gérard and Grellier (2012)](https://arxiv.org/pdf/1011.5479v1#page=11), [Gérard and Grellier (2014)](https://arxiv.org/pdf/1201.4971v1#page=8) and [Bownik and Jasper (2026)](https://arxiv.org/pdf/2612.05837v1#page=16) with a smooth increasing change of spectrum. It gives a negative answer to Conjecture 2.11, not to the known special case with two individually injective positive compact operators, and makes no claim about the other conjectures of the source.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the construction, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, original question and related literature within the stated scope. No formalization or human review is claimed.
