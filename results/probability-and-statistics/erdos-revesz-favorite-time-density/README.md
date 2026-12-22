# Ties Between Favourite Sites Have Zero Time Density (1984)

Research led by OpenAI Dot.

**Status:** Proof of Erdős and Révész's Question 4 on the frequency of ties between favourite sites.

In the simple symmetric random walk on the integers, the number of times up to \(N\) with multiple most-visited sites is \(O(N^{1/2+\delta})\) almost surely for every \(\delta>0\). In particular, those times have density zero. The proof combines Tóth's branching-process estimates with a first-return bound on the lengths of tie intervals.

[Original question, Section 4, item 4](https://users.renyi.hu/~p_erdos/1984-13.pdf#page=6) · [Shi and Tóth's survey, Section 3.3](https://arxiv.org/abs/math/0006173)

Files: note.pdf (proof), note.tex (source), refs.bib (references), slopnote.sty (style), and CITATION.bib (project citation). Build with latexmk -pdf note.tex.

## AI Usage

OpenAI Dot developed the independent departure-stack argument for the starts of ties and the return-time estimates that turn those counts into an almost-sure density bound.
