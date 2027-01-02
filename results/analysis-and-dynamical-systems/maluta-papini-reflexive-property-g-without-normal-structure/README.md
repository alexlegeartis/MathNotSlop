# A reflexive space with property (G) and no normal structure (2014)

Note 2041. First published 27 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

An explicit Hilbert-equivalent norm has property (G) but lacks normal structure. The norm on $\ell_2\oplus\mathbb R$ gives a space isomorphic to $\ell_2$ with absolute Jung constant $J(X)<2$ and self-Jung constant $J_{\rm self}(X)=2$. It admits nontrivial diametral convex sets and maximal diametral sets, but no nontrivial complete diametral set.

This answers the linked Main Question 3.2 and Questions 3.3/4.1 in the 11 November 2014 Maluta–Papini report QDD188 (journal publication 2015) by one construction. Crucially, Castillo–Papini 2024 §5 already states the corrected $J=\sqrt2$ for the distinct reflexive space $(\sum_n\ell_\infty^n)_2$, whose self-Jung constant two and normal structure were recorded in QDD188 p12. Uniform separation of the constants alone is prior; the present example also fails normal structure qualitatively. No numerical optimal constant or historical firstness claim.

- [Original report Question 4.1 p. 12](https://www.mate.polimi.it/biblioteca/add/quaderni/qdd188.pdf#page=13) · [Linked questions p. 7](https://www.mate.polimi.it/biblioteca/add/quaderni/qdd188.pdf#page=8)
- [Proof](proof.md) · [PDF](note.pdf) · [TeX](note.tex) · [Bibliography](refs.bib)
- [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/a6a05983ebe70edcdce66b34c4ee7583ac9fce30/results/analysis-and-dynamical-systems/maluta-papini-reflexive-property-g-without-normal-structure/lean)
- [Previous PDF](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/maluta-papini-reflexive-property-g-without-normal-structure/note.pdf)

Grade B: all sixteen accepted exact modules independently replayed and forty-three Main axiom reports standard-only. Two explicit established inputs (not re-proved in Lean): weak compactness of bounded closed convex sets in a Hilbert product and ordinary Hilbert ultrapower representation. The actual norm, two-sided comparison/real homogeneity, all-set absolute radius and Jung suprema, weak-cluster and coordinate-replacement argument, norm preservation under Hilbert ultrapower, genuine diametral/maximal/complete conclusions all verified. Completeness/reflexivity/isomorphism to $\ell_2$ use elementary norm equivalence and coordinate insertion at paper level; no separately checked isomorphism/reflexivity code, the optional unaccepted draft excluded.

**AI Usage:** OpenAI Dot developed the norm, weak-cluster and ultrapower arguments and Lean proof. **AI Reviewers:** Separate OpenAI Dot review checked sources, mathematics, exact formal scope and independent replay.
