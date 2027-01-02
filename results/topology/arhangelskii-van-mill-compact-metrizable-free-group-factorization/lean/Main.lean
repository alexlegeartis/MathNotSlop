import Words
import Small
import UnionZD
import Markov
import Families
import Pieces
import Assembly
import Step
import Canonical

#print axioms AVM.letters
#print axioms AVM.word
#print axioms AVM.letter
#print axioms AVM.letter_mk
#print axioms AVM.letters_zero
#print axioms AVM.word_zero
#print axioms AVM.letters_succ
#print axioms AVM.word_succ
#print axioms AVM.letter_cont
#print axioms AVM.word_cont
#print axioms SmallWords.small
#print axioms SmallWords.clopen_basis
#print axioms SmallWords.sigma
#print axioms AVM.ZD
#print axioms AVM.Walls
#print axioms AVM.grow
#print axioms AVM.union_zd
#print axioms AVM.markovGT
#print axioms AVM.markov_of
#print axioms AVM.markov_hom
#print axioms AVM.markov_lift
#print axioms AVM.universal
#print axioms AVM.markov_t2
#print axioms AVM.Good
#print axioms AVM.good_iff
#print axioms AVM.marked_reduced
#print axioms AVM.mark_twice_reduced
#print axioms AVM.mark_twice_word
#print axioms AVM.good_open
#print axioms AVM.good_sigma
#print axioms AVM.good_cover
#print axioms AVM.Cantor
#print axioms AVM.length
#print axioms AVM.length_one
#print axioms AVM.length_double
#print axioms AVM.cantor_exists
#print axioms AVM.CantorPiece
#print axioms AVM.piece_compact
#print axioms AVM.piece_zd
#print axioms AVM.markers
#print axioms AVM.markers_compact
#print axioms AVM.markers_len
#print axioms AVM.mem_markers
#print axioms AVM.make_piece
#print axioms AVM.piece_preimage
#print axioms AVM.pieces_union
#print axioms AVM.Index
#print axioms AVM.compact_families
#print axioms AVM.factor_countable
#print axioms AVM.factor_uncountable
#print axioms AVM.factorization
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.stepSubgroup
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.Step
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.Step.prop
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.one_apply
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.mul_apply
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.inv_apply
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.ext
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.volume_disagree_le
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.volume_disagree_ne_top
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree_comm
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree_trans
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree_mul
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree_inv
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.disagree_eq_empty_of_volume
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.dist_def
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.dist_mul_le
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.dist_inv_inv'
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.evalHom
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.evalHom_apply
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.exists_eq_of_dist_lt_one
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.exists_Ico_mem_iff
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.pulse
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.pulse_apply
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.abs_clamp_sub_clamp_le
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.mem_Ico_of_ite_ne
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.dist_pulse_le
#print axioms TopologyByExample.OpenProblems.Solutions.TbeOp3572.StepGroup.continuous_pulse
#print axioms TopologyByExample.MarkovFree.exists_finite_letters
#print axioms TopologyByExample.MarkovFree.exists_step_interpolant
#print axioms TopologyByExample.MarkovFree.t2Space_of_step_lifts
#print axioms AVM.markovHausdorff
#print axioms AVM.markov_embed
#print axioms AVM.markov_factorization
#print axioms AVM.tFG
#print axioms AVM.gFG
#print axioms AVM.canonicalTFG
#print axioms AVM.canonicalGFG
#check @AVM.ZD
#check @AVM.length
#check @AVM.factorization
#check @AVM.markovGT
#check @AVM.markov_of
#check @AVM.universal
#check @AVM.markovHausdorff
#check @AVM.markov_embed
set_option pp.explicit true in
#check @AVM.markov_factorization
