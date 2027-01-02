import Base
import Words
import Stage
import Nested
import Origins
import Shift
import Histories
import Arithmetic
import Collapse
import Separation
import Transfer
import Vacuous
import Necessary
import Markers
import Powers
import FinalCollapse
import OrbitClosure
import Result
import Periods
import BaseCycle
import CorePeriod
import OldPeriods
import Outer
import Divides
import Glue
import DivisorResult
import Hyperspace
import BundledResult

#print axioms FGP.ZD
#print axioms FGP.Cantor
#print axioms FGP.FullOrbit
#print axioms FGP.DensePowers
#print axioms FGP.ExternalOrbit
#print axioms FGP.Literal
#print axioms FGP.Extended
#print axioms FGP.ComplementHomeo
#print axioms FGP.Strong
#print axioms FGP.A
#print axioms FGP.Word
#print axioms FGP.mark
#print axioms FGP.allowed
#print axioms FGP.allowed_left
#print axioms FGP.allowed_right
#print axioms FGP.segment
#print axioms FGP.segment_len
#print axioms FGP.segment_get
#print axioms FGP.segment_chain
#print axioms FGP.Copy
#print axioms FGP.copy_refl
#print axioms FGP.copy_trans
#print axioms FGP.copy_app_l
#print axioms FGP.copy_app_r
#print axioms FGP.copy_get
#print axioms FGP.Block
#print axioms FGP.Block.pos
#print axioms FGP.Block.ne
#print axioms FGP.firstBlock
#print axioms FGP.Builder
#print axioms FGP.marker_lt
#print axioms FGP.Builder.init
#print axioms FGP.appendBlock
#print axioms FGP.append_length
#print axioms FGP.append_old
#print axioms FGP.append_new
#print axioms FGP.append_gap
#print axioms FGP.Builder.extend
#print axioms FGP.Builder.old
#print axioms FGP.Builder.new
#print axioms FGP.Builder.gap
#print axioms FGP.Builder.extend_len
#print axioms FGP.padLen
#print axioms FGP.pad_res
#print axioms FGP.samples
#print axioms FGP.samples_keep
#print axioms FGP.samples_hit
#print axioms FGP.residues
#print axioms FGP.residues_keep
#print axioms FGP.residues_hit
#print axioms FGP.modulus
#print axioms FGP.modulus_pos
#print axioms FGP.modulus_dvd
#print axioms FGP.Next
#print axioms FGP.next
#print axioms FGP.stages
#print axioms FGP.stage_copy
#print axioms FGP.stage_origin
#print axioms FGP.leftEnd
#print axioms FGP.rightEnd
#print axioms FGP.left_succ
#print axioms FGP.left_growth
#print axioms FGP.right_growth
#print axioms FGP.left_bound
#print axioms FGP.right_bound
#print axioms FGP.inside
#print axioms FGP.inside_succ
#print axioms FGP.inside_mono
#print axioms FGP.inside_exists
#print axioms FGP.offset
#print axioms FGP.offset_lt
#print axioms FGP.offset_add
#print axioms FGP.offset_succ
#print axioms FGP.inside_index
#print axioms FGP.offset_index
#print axioms FGP.placed
#print axioms FGP.placed_inside
#print axioms FGP.placed_succ
#print axioms FGP.placed_mono
#print axioms FGP.z
#print axioms FGP.z_eq
#print axioms FGP.Occurs
#print axioms FGP.stage_occurs
#print axioms FGP.occurs_copy
#print axioms FGP.z_mark
#print axioms FGP.z_allowed
#print axioms FGP.z_sample
#print axioms FGP.origin_between
#print axioms FGP.z_origin
#print axioms FGP.Seq
#print axioms FGP.rot
#print axioms FGP.rot_zero
#print axioms FGP.rot_add
#print axioms FGP.continuous_rot
#print axioms FGP.marker_clopen
#print axioms FGP.OrbitSet
#print axioms FGP.orbitClosure
#print axioms FGP.Y
#print axioms FGP.orb
#print axioms FGP.orb_dense
#print axioms FGP.rot_mem
#print axioms FGP.sys
#print axioms FGP.B
#print axioms FGP.B_iff
#print axioms FGP.B_closed
#print axioms FGP.B_preserve
#print axioms FGP.orb_external
#print axioms FGP.B_thin
#print axioms FGP.Y_nonempty
#print axioms FGP.Y_compact
#print axioms FGP.closed_allowed
#print axioms FGP.allowedY
#print axioms FGP.Y_metrizable
#print axioms FGP.Y_zd
#print axioms FGP.back
#print axioms FGP.back_ok
#print axioms FGP.hist
#print axioms FGP.hist_zero
#print axioms FGP.hist_full
#print axioms FGP.hist_iter
#print axioms FGP.window_bound
#print axioms FGP.history_mem
#print axioms FGP.background_nonempty
#print axioms FGP.coord
#print axioms FGP.coord_cont
#print axioms FGP.coord_surj
#print axioms FGP.coord_comm
#print axioms FGP.residue_select
#print axioms FGP.multiple_in_interval
#print axioms FGP.Collapse.tag
#print axioms FGP.Collapse.Space
#print axioms FGP.Collapse.q
#print axioms FGP.Collapse.onto
#print axioms FGP.Collapse.eq
#print axioms FGP.Collapse.single
#print axioms FGP.Collapse.inside
#print axioms FGP.Collapse.i
#print axioms FGP.Collapse.ib
#print axioms FGP.Collapse.inj
#print axioms FGP.Collapse.mem
#print axioms FGP.Collapse.quotient
#print axioms FGP.Collapse.cq
#print axioms FGP.Collapse.F
#print axioms FGP.Collapse.comm
#print axioms FGP.Collapse.cf
#print axioms FGP.Collapse.restrict
#print axioms FGP.Collapse.descend
#print axioms FGP.Collapse.apart
#print axioms FGP.Collapse.separated
#print axioms FGP.Collapse.embedding
#print axioms FGP.Collapse.metric
#print axioms FGP.Collapse.thin
#print axioms FGP.Collapse.perfect
#print axioms FGP.Collapse.invmem
#print axioms FGP.Collapse.surj
#print axioms FGP.Collapse.injF
#print axioms FGP.Collapse.powers
#print axioms FGP.Bits264
#print axioms FGP.addZero
#print axioms FGP.zeroEmb
#print axioms FGP.pad
#print axioms FGP.zero_mem
#print axioms FGP.pad_no_ext
#print axioms FGP.flipAt
#print axioms FGP.flip_tends
#print axioms FGP.flip_ne
#print axioms FGP.pad_perfect
#print axioms FGP.pad_extended
#print axioms FGP.onto_of_external
#print axioms FGP.occurs_closed
#print axioms FGP.marker_occurs
#print axioms FGP.external_occurs
#print axioms FGP.rotY
#print axioms FGP.rotY_zero
#print axioms FGP.rotY_add
#print axioms FGP.rotY_full
#print axioms FGP.full_unique
#print axioms FGP.full_eq_rot
#print axioms FGP.stage_window
#print axioms FGP.dense_rotPowers
#print axioms FGP.dense_powers
#print axioms FGP.rot_injective
#print axioms FGP.period_mul
#print axioms FGP.z_aperiodic
#print axioms FGP.orb_injective
#print axioms FGP.rotY_orb
#print axioms FGP.Y_perfect
#print axioms FGP.Collapse.complement
#print axioms FGP.Collapse.strong
#print axioms FGP.Collapse.result
#print axioms FGP.external_inj
#print axioms FGP.homeo_extension
#print axioms FGP.unique_external
#print axioms FGP.onto_extension
#print axioms FGP.extend_homeo
#print axioms FGP.pad_cantor
#print axioms FGP.extension
#print axioms FGP.no_external_of_nonsurj
#print axioms FGP.extension_external_iff
#print axioms FGP.zd_iff_disconnected
#print axioms FGP.PeriodSet
#print axioms FGP.image_iter
#print axioms FGP.cycle_divisors
#print axioms FGP.perfect_prod_left
#print axioms FGP.cycleRot
#print axioms FGP.cycleRot_periods
#print axioms FGP.cycleRot_cantor
#print axioms FGP.core
#print axioms FGP.iter_range_anti
#print axioms FGP.core_nonempty
#print axioms FGP.core_compact
#print axioms FGP.core_fixed
#print axioms FGP.one_period
#print axioms FGP.image_period_eq
#print axioms FGP.preserve_periods
#print axioms FGP.inner_period
#print axioms FGP.copy_iter
#print axioms FGP.fill_copy
#print axioms FGP.outer_dvd
#print axioms FGP.glue_periods
#print axioms FGP.periods_list
#print axioms FGP.DivisorSet
#print axioms FGP.finite_periods
#print axioms FGP.inducedHomeo
#print axioms FGP.compact_period
#print axioms FGP.periodSet_hyperspace
#print axioms FGP.periodSet_inducedHomeo
#print axioms FGP.finite_periods_hyperspace
#print axioms FGP.literal_extension_zd
#print axioms FGP.onto_extension_zd

#check @FGP.literal_extension_zd
#check @FGP.onto_extension_zd
#check @FGP.onto_extension
#check @FGP.extension
#check @FGP.extension_external_iff
#check @FGP.no_external_of_nonsurj
#check @FGP.extend_homeo
#check @FGP.glue_periods
#check @FGP.finite_periods
#check @FGP.finite_periods_hyperspace
#check @FGP.one_period
