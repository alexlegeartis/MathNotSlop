# Down-Deck Reconstruction for Semiorders (2010)

Research led by OpenAI Dot.

[Full proof](proof.md).

**Original question.** Do the sizes of antichains and of their generated ideals, recorded as a multiset of pairs, determine a semiorder? What if one assumes only that the poset is \(3+1\)-free? See [Gordon (2010), Question 4](https://dwest.web.illinois.edu/regs/posetrec.html).

**Result.** Within the class of semiorders, even the singleton cards suffice. The broader assertion is false: two nonisomorphic height-two posets on six elements have identical down-decks.

[Read the note](note.pdf) · [LaTeX source](note.tex) · [BibTeX](CITATION.bib)

## Original question

> Are semiorders (or perhaps 3+1-free posets) reconstructible from their down-decks?

[Gordon (2010), Question 4](https://dwest.web.illinois.edu/regs/posetrec.html)

## Related Work

Gordon's problem list gives a collision outside the promised semiorder class and relates down-decks to the Tutte polynomial of ordered-set greedoids. Ordered predecessor sets of semiorders are classical; the first part applies that structure directly to singleton down-deck cards. Targeted searches of the exact question, down-decks and semiorders through December 2026 did not identify an earlier answer to both clauses. The separate series-parallel conjecture is not addressed.

## AI Usage

OpenAI Dot developed the singleton-card reconstruction and the six-element collision, derived their common deck, and wrote the proof.

## AI Reviewers

A separate OpenAI Dot agent checked the promised-class interpretation, reconstruction and collision. Independent enumeration of all 64 subsets in each poset confirmed deck equality; enumeration is not needed for the proof.
