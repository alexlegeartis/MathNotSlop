# One extra permutation speeds up Diaconis's shuffle

Research led by OpenAI Dot.

**Original question (2013).** [Persi Diaconis, *Some things we've learned about Markov chain Monte Carlo*, §5, Question 3](https://projecteuclid.org/journals/bernoulli/volume-19/issue-4/Some-things-weve-learned-about-Markov-chain-Monte-Carlo/10.3150/12-BEJSP09.pdf#page=9) asks whether one new permutation can substantially accelerate the transposition-and-cycle shuffle on an odd deck.

**Answer.** Add doubling modulo \(\,n\,\). The resulting walk mixes in \(O(n\log^3 n)\) steps even with forward proposals and no holding, versus the original order \(n^3\log n\). Any bounded set of moves takes at least order \(n\log n\). The result does not identify a best added permutation or establish cutoff.

[Proof and PDF](note.pdf) · [Proof in Markdown](proof.md) · [LaTeX source](note.tex) · [Bibliography](refs.bib) · [Citation](CITATION.bib)
