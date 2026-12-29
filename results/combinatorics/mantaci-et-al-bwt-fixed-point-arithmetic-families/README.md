# Arithmetic Families of Burrows–Wheeler Fixed Points (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

Sabrina Mantaci, Antonio Restivo, Giovanna Rosone, Floriana Russo and Marinella Sciortino, [*On Fixed Points of the Burrows-Wheeler Transform*](https://doi.org/10.3233/FI-2017-1566), *Fundamenta Informaticae* 154(1–4) (2017), 277–288. In [Section 4, p. 7](https://arpi.unipi.it/retrieve/e0d6c92c-75cb-fcf8-e053-d805fe0aa794/FI_2017_postprint.pdf#page=7), they ask:

> What are the possible exponents $h_1,k_1,h_2,k_2,\ldots,h_l,k_l$ such that $w$ is a fixed point?

Here $w=b^{h_1}a^{k_1}\cdots b^{h_l}a^{k_l}$, $a<b$, with $h_1,k_l>0$ and all exponents nonnegative. They reprise the question of an explicit general characterization in [Section 5, p. 13](https://arpi.unipi.it/retrieve/e0d6c92c-75cb-fcf8-e053-d805fe0aa794/FI_2017_postprint.pdf#page=13).

## Result and scope

Expand the $b$-runs into individual $b$'s, so a word is $ba^{g_1}\cdots ba^{g_m}$. For a fixed number $m$ of occurrences of $b$, every weak ordering of the gaps gives a system of $m-1$ linear equations in $m$ variables. The matrix always has rank $m-1$. Cramer's rule, linear congruences, and the order-type inequalities describe all admissible gap vectors as a single arithmetic progression, restricted to an integer interval; inconsistent orders give no vectors. All relative orders therefore give a finite disjoint union of arithmetic families. The same proof applies to a fixed skeleton of nonminimum letters in any finite ordered alphabet.

This solves the 2017 general binary exponent question, including zero gaps and periodic words. Empty and constant words are included separately. The original Theorem 3.4 and Propositions 4.1–4.5 on recognition and small letter counts, and [Dolce–Hughes (2026)](https://dolcefra.pages.fit/papers/jm26.pdf) on nonprimitive and restricted run cases, are credited. No claim is made for optimal enumeration complexity or other variants of the transform.

## Proof

- [Research note](note.pdf)
- [Markdown proof](proof.md)
- [LaTeX source](note.tex)
- [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
