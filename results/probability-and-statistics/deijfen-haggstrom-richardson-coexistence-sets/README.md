# Which Richardson coexistence sets can occur? (2005)

Note 807. Research led by OpenAI Dot. First published 23 December 2026; revised 1 January 2027.

We prove that every union of a relatively open and a countable subset of $[1,\infty)$ is the coexistence set of a connected graph of maximum degree three for the two-type Richardson model. This answers Deijfen and Häggström's 2005 question about countable sets with accumulation points and attains their necessary condition for coexistence sets on bounded-degree graphs. We use their spine and bridge races with a schedule that eliminates finitely many remaining incompatible sides after the main spine's color stabilizes.

- [Proof](proof.md)
- [PDF](note.pdf)
- [Original question, Section 4, p. 14 (2005 preprint)](https://www.math.chalmers.se/Math/Research/Preprints/2005/45.pdf#page=18); [p. 342 in the 2006 journal article](https://gup.ub.gu.se/file/54427#page=12)
- [Original article and boundary theorem](https://doi.org/10.1214/EJP.v11-321)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c90bc957f43c510b95117b74bcf4337722ddab97/results/probability-and-statistics/deijfen-haggstrom-richardson-coexistence-sets/lean)
- [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/deijfen-haggstrom-richardson-coexistence-sets/note.pdf)

The coexistence criterion is for countable connected simple bounded-degree graphs and existential deterministic finite initial configurations. The Lean proof uses the generic standard Richardson construction and the earlier boundary theorem as two explicit established inputs; the new graph, clock comparisons, probability bounds and realization are checked. The earlier individual band constructions and boundary necessity are explicitly credited. The lattice question and competing growth with dormant random seeds are distinct.
