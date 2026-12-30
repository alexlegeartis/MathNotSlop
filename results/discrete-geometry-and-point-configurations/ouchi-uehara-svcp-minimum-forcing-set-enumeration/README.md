# Enumerating minimum forcing sets of single-vertex crease patterns (2019)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## Result

Given a fixed flat-foldable single-vertex crease pattern with $n$ labelled creases and a prescribed mountain–valley assignment, an $O(n)$-gate polynomial recurrence computes the generating polynomial of all forcing subsets. Its first nonzero coefficient counts the minimum forcing sets, and the same recurrence enumerates them without repetition, with polynomial delay and polynomial working space in the exact-angle comparison model. The two-state invariant on the geometric crimp forest distinguishes a unique target-output completion from the possibility of reversing that output.

Original question: Ouchi and Uehara, [2019 CCCG proceedings, Section 6, p. 176](https://sites.ualberta.ca/~cccg2019/cccg2019_proceedings.pdf#page=186); [2020 published version, Section 6, p. 804](https://www.jstage.jst.go.jp/article/ipsjjip/28/0/28_800/_pdf#page=5), *Journal of Information Processing* 28 (2020), 800–805, DOI [10.2197/ipsjjip.28.800](https://doi.org/10.2197/ipsjjip.28.800). Also repeated in [Ouchi's doctoral thesis, Chapter 5 (2020)](https://dspace.jaist.ac.jp/dspace/bitstream/10119/16649/2/paper.pdf#page=58).

The classical crimp constraints and earlier forest constructions are credited, as is Ouchi–Uehara's minimum-cardinality formula. This result counts and lists forcing subsets of a specified single-vertex assignment, not all valid assignments, layer orders, or forcing sets of arbitrary multiple-vertex crease patterns.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib)

## AI Usage

OpenAI Dot developed the two-state target-specific recurrence, the coefficient and enumeration arguments, and the mathematical exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, geometric constraints, polynomial recurrences, complexity and enumeration proof, and relevant prior work.
