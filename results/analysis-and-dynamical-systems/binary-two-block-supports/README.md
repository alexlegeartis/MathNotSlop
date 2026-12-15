# Forbidden Words in Binary Two-Block Factors

**Question.** Must a shortest forbidden word in a stationary one-dependent binary process be constant, 101 or 010? [De Valk (1994), Introduction, p. 23, no. 15](https://ir.cwi.nl/pub/13206/13206D.pdf#page=27); [p. 156, no. 2](https://ir.cwi.nl/pub/13206/13206D.pdf#page=160).

**Answer.** No. Already on three equiprobable input letters, two-block factors give 10101 and 11011 as shortest forbidden words.

**Scope.** We classify the entire support of every binary two-block factor of i.i.d. inputs on an arbitrary probability space. Either every word occurs or the support consists exactly of words avoiding one pattern. Up to exchange of letters the possibilities are $1^a$, $1^a0\,1^a$ and $1(01)^a$, for $a\ge 1$. We also determine the minimal representation dimension for these shortest patterns, assuming only one-dependence. We do not claim the support classification for all one-dependent processes.

[Proof (PDF)](note.pdf) · [Proof (Markdown)](solution.md) · [LaTeX](note.tex) · [Exact finite checks](check.py)

**Check.** Run `python3 check.py` to verify examples with parameters 1–5 and all 66,066 directed binary colorings on 1–4 vertices. Product automata test all word lengths. These checks are independent of the proof.

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026
