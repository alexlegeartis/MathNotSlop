# Cantor extensions with a totally minimal complement (2016)

Note 2409. Alexey Kravatskiy. First published 29 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

We prove that every nonempty compact metrizable zero-dimensional system admits a Cantor extension whose exterior full orbits are dense under every positive power. Exterior full orbits are possible exactly for surjective base maps. A homeomorphic base admits a homeomorphic extension. Every finite nonempty union of positive divisor sets thus occurs as an exact hyperspace period set of a Cantor homeomorphism, answering the linked questions of Fernández, Good and Puljiz (2016).

- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [References](refs.bib)
- [Original 2016 question](https://arxiv.org/pdf/1602.03127v1#page=17) · [Accepted manuscript](https://pure-oai.bham.ac.uk/ws/portalfiles/portal/31936355/periodicity_20_Sep_rev.pdf#page=20) · [Puljiz thesis, p.85](https://matep.github.io/theses/Puljiz17PhD.pdf#page=94)
- [Lean](lean/) · [Reproduction](https://github.com/alexlegeartis/MathNotSlop/tree/5402f6187fd49584f11f0b6cfc666ab143932c9c/results/topology/fernandez-good-puljiz-relative-total-minimality-extension/lean) · [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/topology/fernandez-good-puljiz-relative-total-minimality-extension/note.pdf)

The Lean formalization verifies the complete extension theorem for an arbitrary nonempty compact metrizable space with a clopen basis, including the nonsurjective case, the precise existence criterion for an exterior full orbit, the stronger surjective and homeomorphic variants, and the unique exterior full orbit. The finite residue construction, history projection, quotient separation, Cantor topology, cyclic gluing and the exact finite period set are proved internally. The hyperspace statements use the actual type of nonempty compact subsets and its induced homeomorphism; a nonempty invariant compact core gives period one for every continuous self-map of a nonempty compact Hausdorff space. There are no external theorem parameters (grade A). All 29 accepted modules independently replayed successfully, and all 230 audited statements use only standard Lean axioms or none.

The original paper [2] already constructs an almost-totally-minimal Cantor homeomorphism (Theorem 6.1 of v1) and two-generator period sets (§7), and proposes the cyclic gluing used here. Puljiz’s thesis [3, Theorem 4.21] provides an extension of a prescribed minimal zero-dimensional system; Theorem 4.26 gives two-generator examples.  The earlier marker construction in Salo’s Lemma 3 [4, p. 19] for finite-alphabet quasiminimal subshifts yields ordinary dense orbits of points containing a new marker, not the arbitrary compact-alphabet relative extension with all positive powers. Salo’s sparse-trace subshifts [5] and Artigue’s almost minimal subshift with a common expansivity constant for positive powers [1] are related, but do not give this extension. In particular Salo’s 22 December 2026 preprint [6, pp. 5–6] already reports Lean formalizations of total minimality and unique sampling on arithmetic progressions for an infinite binary subshift. Its nested residue mechanism is related to ours. The reported Lean theorems were inspected, but the linked repository was inaccessible, and no independent replay was performed. The earlier work does not state the prescribed-system extension or subsequent hyperspace gluing. No priority or first-formalization claim is made.

## AI Usage

OpenAI Dot developed the marker-word construction, quotient and hyperspace gluing argument, and the Lean formalization, building on the authors’ gluing proposal and the earlier methods credited above.

## AI Reviewers

A separate OpenAI Dot review reconstructed the mathematical proof, checked the original questions and related prior work, verified the exact formal scope and independently replayed all accepted Lean sources. This is AI review.
