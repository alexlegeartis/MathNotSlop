# Finite bases of toric permutation closures (2010)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 24 December 2026; revised 1 January 2027.

We prove that cyclic and lift closures of a labelled well-quasi-ordered permutation class are labelled well-quasi-ordered, as is their composition, the toric closure. In particular, the closures are finitely based. This answers Problem 1 of Jean-Luc Baril's 2010 manuscript (published in 2011) affirmatively for the toric closure of the class of 231-avoiders. We also give a terminating method to compute its minimal forbidden patterns by a finite-tree automaton.

[PDF](note.pdf) · [Proof](proof.md) · [TeX source](note.tex) · [Bibliography](refs.bib) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/77bdf3be8dc9e76c17c8894f6d5f003bb143be68/results/combinatorics-and-graph-theory/baril-toric-closure-av231/lean)

Original [Problem 1, author manuscript p. 11](https://jl.baril.u-bourgogne.fr/atkinson.pdf#page=11) (2010; published 2011). This theorem treats toric closure of 231-avoiders and the general labelled-WQO closure theorem, not the general decidability question for arbitrary finite bases, other decreasing-pattern cases or a numerical basis list.

## Verification

The Lean formalization verifies the cut construction in the two-order model, both closure compositions, the finite-label bounds and the equivalence with ordinary permutations without further theorem hypotheses. The finite-basis implication and its application to 231-avoiders use two established inputs of Brignall and Vatter [4, Proposition 2.3 and Corollary 7.6]. The companion additionally uses the ordinary tree bijection [5, Proposition 2.4] and the general effective MSO-to-finite-tree-automata theorem [7, 6, 8] as explicit theorem inputs. The marked encoding, recognition sentence, correctness, pumping bound, finite enumeration and normalization of the output are verified relative to these inputs. The compiler itself and a numerical basis computation are not implemented. All thirteen modules were independently replayed and the eleven reported axiom checks use only standard Lean axioms.

The generic MSO recognizability theorem was already formalized in the [Lax Archive (11 August 2026)](https://github.com/szymtor/lax53/blob/3118d745111e9436fdf6d4c44e3c2185ccdac5b0/proofs/Lax53Proofs/MSOToTreeAutomata.lean#L18), and [cslib-frontier (12 December 2026)](https://github.com/cslib-community/cslib-frontier/blob/6bdf90b980fdb5598e20166f093b088cf17798b0/CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean#L372) includes the deterministic recognizability version and a [general tree pumping lemma](https://github.com/cslib-community/cslib-frontier/blob/6bdf90b980fdb5598e20166f093b088cf17798b0/CslibFrontier/Computability/Automata/Tree/Ogden.lean#L842). These are earlier generic results, not formalizations of Baril's basis problem. They are not imported or replayed here.

## AI Usage

OpenAI Dot developed the cut-label reduction, finite-tree basis method and corresponding formal proof.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs and formal coverage, independently replaying the thirteen modules. This is not human peer review.

## Revision history

The revision makes the cut-label bounds and tree encoding explicit, gives the full recognition sentence and proves the precise root-to-null path bound; it also adds formal verification. The results of the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/baril-toric-closure-av231/note.pdf) are unchanged.
