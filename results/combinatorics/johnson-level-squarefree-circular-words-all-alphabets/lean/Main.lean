import Base
import Safety
import Insertion
import FourCore
import Select
import CoreCount
import Balance
import Result
import Alphabet

-- Kernel audit of all public claims, definitions and instances.
#print axioms Johnson.CSF
#print axioms Johnson.Level
#print axioms Johnson.allowedCore
#print axioms Johnson.TernaryExistence
#print axioms Johnson.csf_iff_rotations
#print axioms Johnson.csf_of_prefix_test
#print axioms Johnson.csf_nodup
#print axioms Johnson.csf_equiv
#print axioms Johnson.oldLetter
#print axioms Johnson.project
#print axioms Johnson.project_nil
#print axioms Johnson.project_old
#print axioms Johnson.project_new
#print axioms Johnson.project_append
#print axioms Johnson.project_map_new
#print axioms Johnson.SafeRuns
#print axioms Johnson.StartsOld
#print axioms Johnson.safe_nil
#print axioms Johnson.new_prefix
#print axioms Johnson.safe_old_cons
#print axioms Johnson.safe_gap_append
#print axioms Johnson.weave
#print axioms Johnson.weave_project
#print axioms Johnson.weave_start
#print axioms Johnson.weave_safe_tail
#print axioms Johnson.weave_safe_double
#print axioms Johnson.weave_csf
#print axioms Johnson.lawfulSumBEq
#print axioms Johnson.prescribedGap
#print axioms Johnson.prescribed_nodup
#print axioms Johnson.prescribed_mem
#print axioms Johnson.prescribed_count
#print axioms Johnson.old_absent_new
#print axioms Johnson.weave_old_count
#print axioms Johnson.weave_new_count
#print axioms Johnson.gap_insertion
#print axioms Johnson.fourCore
#print axioms Johnson.four_length
#print axioms Johnson.four_count
#print axioms Johnson.four_prefix_check
#print axioms Johnson.four_csf
#print axioms Johnson.selectCore
#print axioms Johnson.ternary_bounds
#print axioms Johnson.total_count
#print axioms Johnson.sum_high
#print axioms Johnson.extensionCounts
#print axioms Johnson.extension_bounds
#print axioms Johnson.extension_sum
#print axioms Johnson.count_transfer
#print axioms Johnson.extend_level
#print axioms Johnson.distinct_word
#print axioms Johnson.ternary_extension
#print axioms Johnson.four_extension
#print axioms Johnson.all_alphabets
#print axioms Johnson.johnson_conjecture
#print axioms Johnson.csf_rotate
#print axioms Johnson.level_rotate
#print axioms Johnson.all_finite_alphabets
#print axioms Johnson.johnson_for_every_alphabet
