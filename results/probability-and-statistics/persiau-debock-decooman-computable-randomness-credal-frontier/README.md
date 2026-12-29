# A Unique Limiting Credal Set for Computable Randomness (2020)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Floris Persiau, Jasper De Bock and Gert de Cooman, *Computable randomness is about more than probabilities*, in *Scalable Uncertainty Management (SUM 2020)*, LNAI 12322 (2020), pp. 172–186, [doi:10.1007/978-3-030-58449-8_12](https://doi.org/10.1007/978-3-030-58449-8_12). [ArXiv:2005.00471v1, §§6 and 8](https://arxiv.org/pdf/2005.00471v1#page=12), first submitted 1 May 2020. In [§8, p. 185](https://users.ugent.be/~jdbock/documents/FP-2020-SUM-paper.pdf#page=14), the authors conjecture that

> every path \(\omega\) is ‘almost’ computably random for a unique maximally informative coherent lower expectation.

The 2026 [follow-up, author PDF p. 21](https://users.ugent.be/~jdbock/documents/FP-2025-JCSS-paper.pdf#page=21), returns to the general finite-alphabet question for several notions of randomness.

## Result and scope

For any finite alphabet and infinite path \(\omega\), the common intersection \(C_\omega\) of all compact convex credal sets for which the path is computably random is nonempty. Every convex enlargement \((1-\epsilon)C_\omega+\epsilon\Delta\), \(0<\epsilon<1\), also makes the path random, where \(\Delta\) is the probability simplex. Thus \(C_\omega\) represents the coherent pointwise supremum of all lower expectations for which the path is random and gives the unique smallest almost-random credal set. The proof combines compactness, negative polar cones, a finite table of strictly fair rational gains, and product dominance of computable test supermartingales.

This proves the whole 2020 approximation conjecture and the linked 2026 question for computable randomness. It does not assert exact attainment of the supremum, effective computation of \(C_\omega\), or resolution of the analogous questions for other randomness notions. Earlier binary finite-intersection and approximation results, particularly [de Cooman and De Bock (2017)](https://arxiv.org/pdf/1703.00931v1#page=8) and the [expanded 2022 paper, Proposition 32](https://users.ugent.be/~jdbock/documents/GdC-2021-IJAR-paper.pdf#page=27), are credited.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
