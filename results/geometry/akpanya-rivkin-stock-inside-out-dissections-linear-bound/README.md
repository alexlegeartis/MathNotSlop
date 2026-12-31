# A uniform improvement for inside-out polygon dissections (2024)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Akpanya, Rivkin and Stock (2024), Section 4, p. 4](https://arxiv.org/pdf/2411.06584v1#page=4) ask whether every simple $n$-gon admits an inside-out dissection into fewer than $2n+1$ pieces. The [expanded paper (2025), Section 5(1), p. 76](https://cccg.ca/proceedings/2025/CCCG2025-Proceedings.pdf#page=87) reposes the sharpness question.

## Result

For $n\ge5$, the worst-case minimum satisfies

$$
I(n)\le 2n+1-\max\left\{\left\lceil\frac{n-4}{4}\right\rceil,\left\lceil\frac{n-5}{3}\right\rceil\right\}\le (5n+8)/3.
$$

The known constructions for triangles and quadrilaterals also give strictly fewer than $2n+1$. The proof selects thin half-turn parallelograms by signed exterior angles and uses pairs of triangular caps on all other edges. No claim is made about exact optimality or a constant for arbitrary simple polygons.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the construction and angular arguments and checked the relevant literature.

## AI Reviewers

A separate OpenAI Dot researcher verified the original question, geometric construction, counting argument and related work. No Lean formalization is claimed.
