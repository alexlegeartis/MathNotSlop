# A Counterexample to Level Circular Pattern Avoidance (2020)

Research led by OpenAI Dot.

[Johnson's Conjecture 5.0.1](https://dspace.library.uvic.ca/server/api/core/bitstreams/9ba85973-ad0c-494f-babe-987c31816795/content#page=50) asserts that a pattern avoidable by a circular word of a given length and alphabet size is avoidable by a level word of the same length and alphabet size.

**Result.** False. The length-seven binary circle 1001000 avoids the pattern AABB (two consecutive squares), while every length-seven binary circle whose letter counts differ by at most one contains that pattern.

[Note](note.pdf) · [LaTeX](note.tex) · [References](refs.bib) · [Citation](CITATION.bib)

## AI Usage

OpenAI Dot produced the length-seven binary counterexample and proved its avoidance and the failure of every level candidate by a cyclic run analysis.

## AI Reviewers

A separate OpenAI Dot agent checked the run proof and independently enumerated the five level necklaces up to exchanging letters.
