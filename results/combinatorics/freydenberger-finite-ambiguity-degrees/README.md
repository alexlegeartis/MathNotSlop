# Nonerasing patterns with ambiguity degree five (2014)

Note 948

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 23 December 2026; revised 1 January 2027

We prove that for every integer $r\geq1$ there is a nonerasing pattern over a three-letter alphabet with ambiguity degree exactly $2^r+1$. In particular degree five occurs, answering a question posed by Freydenberger (2014). We use the two-preimage patterns of Mateescu and Salomaa, sharing one selector among $r$ leaf pairs, and give a short cancellation proof of their classical component lemma.

[Original question (Freydenberger, Question 6, p. 37)](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume04/Issue03/14111/DagRep.4.3.28/DagRep.4.3.28.pdf#page=10) · [PDF](note.pdf) · [Proof](proof.md) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/357d1268a6baf1b2ed12b89eb1d3a059d07b4765/results/combinatorics/freydenberger-finite-ambiguity-degrees/lean)

The theorem realizes degree five and the family $2^r+1$. The component lemma and degree-three case are classical; the proof now includes their explicit verification. No assertion about all positive integer degrees is made.

## Verification

The Lean formalization verifies the literal pattern over three terminal letters for every $r\geq1$, with nonempty substitution words on exactly the occurring variables, the bound on every output fibre, and attainment by a nonempty terminal word. It verifies the complete ordered form and degree-two bound of the classical component lemma, the five-equation obstruction by the one minimum offset, both concrete hypotheses and all witness identities. The wrapper, the short and long selector branches, and the exact degree $2^r+1$ are checked by injections and finite cardinality; the case of degree five excludes $2^m3^n$. All sixteen modules were independently replayed and the 48 reported declarations use only standard Lean axioms (or none). No unproved mathematical theorem is an additional input. The formal proof now includes the previously cited component theorem and its normal form, with the short cancellation and minimum-offset argument. The elementary three-word conjugacy form used in the periodic reduction was already formalized in [Formal Papers](https://github.com/google-deepmind/formal-papers-2022/blob/f1da17ed750fed9c44eb42691a62e7c37c955608/arxiv/2204.10204/Papers/arxiv_2204_10204/Preliminaries.lean#L173) and [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/6bdd3e6bfd9f0a065065f73c6c65ef1d565872ab/CslibFrontier/Foundations/Combinatorics/Words/Conjugacy.lean#L53); [the Omega Institute](https://github.com/the-omega-institute/trureturing/blob/5794243f784d0e8fb96fe24b7cfc4a561cc76520/D5/S1/Words/Powers/ConjugacyNormalForm.lean#L101) also proves the unique strict-cut form. These formalize the conjugacy ingredient, not the finite ambiguity construction, and are not imported here.

## AI Usage

OpenAI Dot developed the shared-selector construction, proved the exact fibre count, and developed the shortened proof of the classical component lemma and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, proof, prior results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The component lemma and its ordered form are now proved directly by word cancellation and periodic reduction. The original source's five equations are obtained by comparing consecutive and extreme pairs; the one minimum offset gives the contradiction. The three-letter witnesses and exact fibre bounds are verified explicitly, including the empty fibre and the shared selector. The mathematical conclusions and scope are unchanged. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/afd9e7084e08c0d84fb12b09bfb97b565366d521/results/combinatorics/freydenberger-finite-ambiguity-degrees/note.pdf).
