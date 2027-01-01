# Uniform directed equipartite Oberwolfach factorizations (2023)

Note 211

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

We prove the uniform-cycle conjecture of Francetić and Šajna (2023) for complete symmetric equipartite digraphs. Their reduction and the earlier triangle theorem leave the case in which the odd prime cycle length equals the part size. We solve it using affine developments of short words of permutations, voltage constructions for five-cycles, and filling Kirkman frames. Lacaze-Masmonteil and Traetta (2026) give another proof of the classification.

[Original question (Francetić and Šajna, Conjecture 10.1, p. 37)](https://arxiv.org/pdf/2303.04308v1#page=37) · [PDF](note.pdf) · [Proof](proof.md) · [Legacy proof path](solution.md) · [Exact supplementary finite-table checker](verify.py) · [Lean sources and verification](https://github.com/alexlegeartis/MathNotSlop/tree/eb6c88cd8762583053d4c94379cfd941676c53a5/results/combinatorics-and-graph-theory/directed-equipartite-oberwolfach/lean)

The complete nontrivial directed uniform-cycle classification for $m\ge1,n,t\ge2$ holds, with divisibility, bipartite parity, and the three stated complete symmetric exceptions. The distinct December 2026 proof by Lacaze-Masmonteil and Traetta has been credited, as have earlier undirected and directed frame methods. No priority-of-circulation claim. The former solution.md path is synchronized with proof.md, and the original standard-library Python finite-table checker is unchanged; the full proof is formalized with the five cited literature premises.

## Verification

The Lean proof verifies the complete classification of actual finite equipartite digraphs through successor permutations on their specified supports and exact unique coverage of all allowed arcs. It proves affine development, local designs, frame assembly and large-order reduction; the six concrete small designs are checked by finite successor and lookup identities. The normalized-to-actual voltage identities are verified, but the generic spanning-tree assignment is explanatory prose, not a separately exported formal theorem.

There are five established mathematical inputs, stated explicitly as theorem premises:

1.  Necessity, including the three complete symmetric digraph exceptions [2, Theorem 1.2 and §3];

2.  the reduction to the two residual families [2, §10, after Conjecture 10.1];

3.  the directed triangle criterion of Wang, Li and Tian [7, Theorem 1.7], with $n\ge3$, $3\mid mn$ and $(m,n)\ne(1,6)$;

4.  the known prime-size cases when $n\ge3$, $t\ge5$ is prime and $n$ is odd or divisible by four or six [2, Theorem 1.5];

5.  the existence of Kirkman frames of type $6^u$ for $u\ge4$ [6, Theorem 4.5], also restated in [5, Lemma 3.1].

The applications, omitted-group multiplicities and residual cases are proved in Lean. All 43 modules were independently replayed successfully; the 14 reported declarations use only standard Lean axioms. The earlier finite-table checker is supplementary, not relied on by the kernel.

Related Lean work in PaperLib already proves the [orientation-doubling bridge](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L310) and the [even-cycle classification for complete symmetric digraphs](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L614) (part size one). Its [undirected equipartite classification](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/SimpleGraph/OberwolfachPillars.lean#L314) is an explicitly assumed literature pillar, not a proved theorem in that development; its [combined even-cycle and odd-order criterion](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/DirectedOberwolfach.lean#L678) uses that pillar. The related [even-cycle bipartite case](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2209.14588/Papers/arxiv_2209_14588/Defs.lean#L587) also has a prior formalization. An [odd-size three-part construction](https://github.com/google-deepmind/formal-papers-2022/blob/52d0e0da7256318b16298f175e93b54a529e2bbd/arxiv/2209.14588/Papers/arxiv_2209_14588/OddCycles.lean#L101) in that development similarly uses the unproved undirected pillar. These cover earlier ingredients, not the general directed equipartite classification, and are not imported here.

## AI Usage

OpenAI Dot developed the directed affine and voltage lifts, constructed and checked the finite designs, revised the exposition and implemented the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the question, mathematical proof, earlier results and formal correspondence, and independently replayed Lean. This is not human peer review.

## Revision history

The affine proof now solves the equations for stage and translation; finite cases use verified successor and inverse lookup tables; the normalized-to-actual voltage direction is explicit. Conclusions are unchanged. Earlier constructions, the December 2026 alternative proof and the five formal premises are credited. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4df37f189a0ee2176728ba226a5af3c5928414f0/results/combinatorics-and-graph-theory/directed-equipartite-oberwolfach/note.pdf).
