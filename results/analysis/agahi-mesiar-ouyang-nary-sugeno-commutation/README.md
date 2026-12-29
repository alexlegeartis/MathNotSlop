# N-ary Sugeno Commutation and Its Equality Cases (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Hamzeh Agahi, Radko Mesiar and Yao Ouyang, [*Further development of Chebyshev type inequalities for Sugeno integrals and T-(S-)evaluators*](https://dml.cz/handle/10338.dmlcz/140053), *Kybernetika* 46(1) (2010), 83–95. The final [Section 4, p. 93](https://dml.cz/bitstream/handle/10338.dmlcz/140053/Kybernetika_46-2010-1_6.pdf#page=12) asks for

> the generalization of equality (3) for $n$-ary case.

In particular the authors ask when the two inequalities (5) and (8) become equalities independently of the input functions. They repeat the unscaled $n$-ary question in [*On some advanced type inequalities for Sugeno integral and T-(S-)evaluators* (2012), p. 75](https://doi.org/10.1016/j.ins.2011.10.021).

## Result and scope

For every arity, an operation $H$ commutes with every Sugeno integral on all comonotone nonnegative input functions if and only if

$$
H(x)=\max_{\varnothing\ne S\subseteq[n]}
       \min\bigl(b_S,\min_{i\in S}x_i\bigr),
$$

where the constants $b_S\in[0,\infty]$ are nondecreasing under inclusion, and the infinite value means no truncation. Thus the commuting operations are exactly the zero-preserving weighted lattice polynomials. Finite maxitive test spaces force the known polynomial form directly from universal commutation. For the contraction inequality (5), the composition of the aggregate with the scale transformation must be a capped minimum, and an equivalent condition on that transformation and the aggregate is given. For the expansion inequality (8) equality requires the identity transformation and the maximum on the tested cube.

Full original 2010 n-ary question and its two equality subcases are resolved as one historical family. Earlier binary studies and the algebraic normal-form and polynomial characterizations of Marichal and Couceiro–Marichal are credited. No claim is made for independent transforms in the strengthened 2012 inequalities or for a new general theory of lattice polynomials.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
