import NonDetermination
import IntervalTrace
import GroupAlgebra
import EndBridge
open StringIP
namespace StringIP
theorem full_counterexample :
    Generates rp ∧ Generates rm ∧ Inv rp ∧ Inv rm ∧ IsString rp ∧ IsString rm ∧
      SameMarks rp rm ∧ IP rp ∧ ¬ IP rm :=
  counterexample (end_internal G)
theorem full_no_class_order_test :
    ¬ ∃ d : (Fin 3→ConjClasses G)→(Fin 2→ℕ)→Prop,
      ∀ r:Fin 3→G, Generates r → Inv r → IsString r → (d (classes r) (orders r) ↔ IP r) :=
  no_class_order_test (end_internal G)
theorem full_interval_trace_iff {K : Type} [Group K] [Fintype K] [DecidableEq K]
    {n:ℕ} (r:Fin n→K) (hv:Inv r) (hs:IsString r) :
    IP r ↔ ∀ a b:Fin n, a<b →
      TraceEq r (Finset.Ioc a b) (Finset.Ico a b) :=
  interval_trace_iff (end_internal K) r hv hs
end StringIP
#check StringIP.full_counterexample
#check StringIP.full_no_class_order_test
#check StringIP.full_interval_trace_iff
#print axioms StringIP.full_counterexample
#print axioms StringIP.full_no_class_order_test
#print axioms StringIP.full_interval_trace_iff
#print axioms StringIP.end_internal
#check StringIP.counterexample
#check StringIP.no_class_order_test
#check StringIP.all_trace_iff
#check StringIP.interval_trace_iff
#check StringIP.interval_literal
#check StringIP.projector_zero
#check StringIP.unique_projector
#check StringIP.reg_injective
#check StringIP.reg_avg
#check StringIP.reg_lap
#print StringIP.EndInput
#print axioms StringIP.card_H
#print axioms StringIP.A_order
#print axioms StringIP.C_order
#print axioms StringIP.Bp_order
#print axioms StringIP.Bm_order
#print axioms StringIP.Xp_order
#print axioms StringIP.Xm_order
#print axioms StringIP.Yp_order
#print axioms StringIP.Ym_order
#print axioms StringIP.Zp_order
#print axioms StringIP.Zm_order
#print axioms StringIP.AC_order
#print axioms StringIP.conjugacy_b
#print axioms StringIP.ac_commute
#print axioms StringIP.pair_card
#print axioms StringIP.IPon_pair
#print axioms StringIP.rp_generates
#print axioms StringIP.rm_generates
#print axioms StringIP.same_marks
#print axioms StringIP.plus_inter
#print axioms StringIP.minus_not_IP
#print axioms StringIP.plus_IP
#print axioms StringIP.counterexample
#print axioms StringIP.classes_same
#print axioms StringIP.orders_same
#print axioms StringIP.no_class_order_test
#print axioms StringIP.P_apply
#print axioms StringIP.trace_P
#print axioms StringIP.trace_PP
#print axioms StringIP.trace_test
#print axioms StringIP.P_idempotent
#print axioms StringIP.energy
#print axioms StringIP.D_kernel
#print axioms StringIP.projector_zero
#print axioms StringIP.unique_projector
#print axioms StringIP.trace_L
#print axioms StringIP.reg_injective
#print axioms StringIP.reg_avg
#print axioms StringIP.reg_lap
#print axioms StringIP.end_test
#print axioms StringIP.all_trace_iff
#print axioms StringIP.interval_trace_iff
#print axioms StringIP.interval_literal
