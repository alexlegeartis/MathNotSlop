# Strictness of the Logan interval bound for doubly positive functions (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Gaál and Révész (2018), p. 3, Eq. (2)](https://arxiv.org/pdf/1803.06409v1#page=3), ask whether the Logan–Efimov–Gaál–Révész upper estimate for the doubly positive translated-interval extremal constant can be improved or is sharp, especially when $2T$ is not an integer.

## Result and scope

Let $C(T)$ be the supremum of
$$
 \frac{\int_{a-T}^{a+T}f(x)\,dx}{\int_{-1}^1f(x)\,dx}
$$
over all real $a$ and nonzero continuous nonnegative positive definite $f$. For every $T>0$ such that $2T\notin\mathbb Z$,
$$
 \lfloor2T\rfloor+1\le C(T)<
 \frac{(\lfloor2T\rfloor+1)(\lfloor2T\rfloor+2)}
 {2(\lfloor2T\rfloor+1-T)}.
$$
The strict upper inequality is uniform over translations and functions for each fixed $T$. The proof analyzes equality in the classical tent bound and uses vague limits, positive definiteness of atomic masses and periodicity. The lower estimate uses the earlier periodic spike construction.

The result answers the noninteger-length sharpness question for actual translates. It does not evaluate the exact constant or treat Logan's broader independent-coefficient majorant problem.

- [Proof](proof.md)
- [PDF](note.pdf)
- [References](refs.bib)

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher verified the proof, the precise source question and the related literature within the stated scope. No formalization or human review is claimed.
