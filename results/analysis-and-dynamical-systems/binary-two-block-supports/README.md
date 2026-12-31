# Forbidden words in binary two-block factors (1994)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 15 December 2026; revised 31 December 2026.

[PDF](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Lean verification](https://github.com/alexlegeartis/MathNotSlop/tree/a002d41c15510bb214d061df2b4e0b1a2e9e064e/results/analysis-and-dynamical-systems/binary-two-block-supports/lean) · [Illustrative finite checks](check.py)

[De Valk (1994), Introduction, p. 23, no. 15](https://ir.cwi.nl/pub/13206/13206D.pdf#page=27) and [Chapter V, p. 156, no. 2](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160) conjectured that every globally shortest forbidden word in a stationary one-dependent binary process is constant, 101 or 010, and that the minimal Hilbert space representation dimensions for those words are respectively the run length or two. The list is false: two three-symbol uniform-input two-block factors have shortest forbidden words 10101 and 11011. The original dimension assertions for the listed words do hold.

Every two-block factor of i.i.d. inputs on any measurable probability space either has full language or consists exactly of words avoiding a unique contiguous forbidden pattern. Up to exchanging zero and one it is $1^a$, $1^a0\,1^a$ or $1(01)^a$, $a\ge1$; every listed language is attained. For every stationary one-dependent process with such a globally shortest word, even if not a two-block factor, the minimal dimensions are $a$, $a+1$, $a+1$, respectively. We do not classify the supports of all one-dependent processes.

De Valk's p. 145 already constructs the originally listed shortest words. His [1993 article](https://doi.org/10.1214/aop/1176989130) is reproduced in Chapter V of the 1994 book, where the exact conjecture is located; [Polishchuk and Positselski (2005), p. 147](https://doi.org/10.1090/ulect/037/07) restate its list. Matúš's earlier directed graph event argument, Alon and Feldheim's Ramsey result on constant blocks, and the known general probability identities and representations are discussed in the proof. No exhaustive historical priority is asserted.

The full mathematical scope is verified in Lean, including actual stationary bi-infinite laws, exact finite-support approximation on arbitrary measurable spaces, the two counterexamples, all realizations and both HSR dimension bounds. All nineteen modules were independently replayed without additional theorem premises. The unchanged script `python3 check.py` independently illustrates the finite examples for parameters 1–5 and enumerates all 66,066 directed binary colorings on 1–4 vertices; these numerical checks are not assumptions or a substitute for proof.
