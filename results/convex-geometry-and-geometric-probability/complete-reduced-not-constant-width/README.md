# A Complete and Reduced Body without Constant Width

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.

[Brandenberg–González Merino–Jahn–Martini (2016), Open Questions 3.1 and 3.11](https://arxiv.org/abs/1602.07531) asked whether a convex body that is both complete and reduced must have constant width, and whether a related asymmetry containment always holds. The 2023 survey of He–Martini–Wu still presents the main question.

We construct a six-vertex polytope in an ordinary three-dimensional normed space, with diameter 1 and minimum width 21/22, that is both complete and reduced. Its vertices have coordinates in [-2,2], and the rational symmetric unit ball is obtained by intersecting a dilated difference body with the original facet slabs. Both questions are thereby refuted using one geometric construction. No minimality or smooth-norm claim is made.

[Note (PDF)](note.pdf) · [References](refs.bib) · [Exact verifier](verify.py) · [BibTeX](CITATION.bib).

Run the dependency-free verifier using `python verify.py`. It checks the six exposed vertices, complete facet list, and 48 exact slab inequalities.

**AI Usage.** OpenAI Dot developed the proof and found the witness. **AI Reviewers.** An independent OpenAI reviewer passed the exact geometric arguments and independently checked the integer certificate.
