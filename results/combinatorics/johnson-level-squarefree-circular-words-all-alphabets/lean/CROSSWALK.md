# Note 2084: proof crosswalk

The proof follows the gap-insertion construction, with explicit control of the cyclic seam, a finite kernel-checked four-letter core, and a grouped version of the same quotient/remainder choices. The original source is Johnson (2020), Conjecture 5.0.2, printed p.43 (not its separate Question 5.0.2 about frequencies).

## Original circular-word semantics

Circles are split-and-rejoined lists; a square has two equal nonempty halves. Every conjugate and every contiguous factor is included, and the property is invariant under choosing a different representative.

[`CSF`](Base.lean#L13), [`Level`](Base.lean#L16), [`csf_iff_rotations`](Base.lean#L28), [`csf_of_prefix_test`](Base.lean#L39), [`csf_equiv`](Base.lean#L57), [`csf_rotate`](Alphabet.lean#L8), [`level_rotate`](Alphabet.lean#L15).

## Gap insertion

Each original letter is followed by its allocated gap. Projecting erases the entire new alphabet; every new-only factor in the doubled word lies in a single distinct-letter gap. This proves circular square-freeness even across the seam.

[`oldLetter`](Safety.lean#L8), [`project`](Safety.lean#L12), [`weave`](Safety.lean#L82), [`weave_project`](Safety.lean#L86), [`new_prefix`](Safety.lean#L42), [`safe_gap_append`](Safety.lean#L67), [`weave_safe_tail`](Safety.lean#L98), [`weave_safe_double`](Safety.lean#L111), [`weave_csf`](Safety.lean#L120).

## Exact prescribed multiplicities

The gap lists contain each new letter once in each of its first prescribed gaps. Count identities preserve every old count and give precisely the new counts.

[`prescribedGap`](Insertion.lean#L34), [`prescribed_nodup`](Insertion.lean#L37), [`prescribed_count`](Insertion.lean#L44), [`lawfulSumBEq`](Insertion.lean#L10), [`weave_old_count`](Insertion.lean#L54), [`weave_new_count`](Insertion.lean#L61), [`gap_insertion`](Insertion.lean#L71).

## The four-letter core

The literal word 012302310312 has length twelve, each letter occurring thrice; all twelve cyclic starts and all possible positive half-lengths are covered by a small kernel decision. The prefix test is sufficient for all circular factors.

[`fourCore`](FourCore.lean#L7), [`four_length`](FourCore.lean#L9), [`four_count`](FourCore.lean#L11), [`four_prefix_check`](FourCore.lean#L15), [`four_csf`](FourCore.lean#L20).

## Core selection and balance

The prior ternary existence theorem supplies only the chosen nonexceptional length. The pairwise counts and length force the two allowed multiplicities. Arithmetic selects a safe core and the remaining high counts; actual extension and relabeling preserve levelness and square-freeness.

[`allowedCore`](Base.lean#L19), [`TernaryExistence`](Base.lean#L24), [`ternary_bounds`](CoreCount.lean#L5), [`selectCore`](Select.lean#L3), [`total_count`](Balance.lean#L14), [`extensionCounts`](Balance.lean#L41), [`extension_sum`](Balance.lean#L49), [`extend_level`](Balance.lean#L61), [`distinct_word`](Balance.lean#L86), [`ternary_extension`](Result.lean#L10), [`four_extension`](Result.lean#L29).

## Exact answer and stronger endpoint

The construction applies for every k≥3 and n≥18, hence the literal n>18. The disjoint-sum construction is relabeled to any actual finite alphabet.

[`all_alphabets`](Result.lean#L42), [`johnson_conjecture`](Result.lean#L67), [`all_finite_alphabets`](Alphabet.lean#L22), [`johnson_for_every_alphabet`](Alphabet.lean#L32).

## Known external theorem and scope

Currie–Johnson, arXiv:2005.06235v4, Main Theorem (p.2; proof §8 p.22), supplies the sole mathematical input, the existence of the stated level ternary circular square-free words outside the six exceptional positive lengths. The precise interface is [`TernaryExistence`](Base.lean#L24). The exact proof of the larger-alphabet conclusion, including the stronger endpoint n=18, is checked relative to this classical prior (grade B). No assertion is made for arbitrary patterns or the adjacent frequency extremum questions. Ordinary finite kernel decisions are used only for the explicit four-letter core and finite ordinal facts.

The earlier replacement construction in Johnson’s Lemma 4.3.2 and Currie–Johnson’s binary-circular-word paper, arXiv:2005.09742v1 §3 p.6 after Theorem 4, changes an old count before a Fraenkel–Simpson morphism. The present simultaneous gap insertion preserves all old counts and increases length. The prior ternary theorem and alphabet-enlargement mechanism are credited; no claim of firstness.
