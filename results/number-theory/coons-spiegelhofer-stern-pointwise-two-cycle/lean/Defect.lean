import Norm
import Parity
noncomputable section
open Filter Set Topology
namespace CSS

def badPair (d : ℕ→Bool) (t i : ℕ) : Prop := d (t+2*i) = d (t+2*i+1)
instance (d : ℕ→Bool) (t : ℕ) : DecidablePred (badPair d t) := fun i =>
  inferInstanceAs (Decidable (d (t+2*i) = d (t+2*i+1)))

theorem pair_contraction (d : ℕ→Bool) (t i : ℕ) :
    normSq (run d (t+2*(i+1))) ≤
      (if badPair d t i then q else 1)*normSq (run d (t+2*i)) := by
  rw [show t+2*(i+1)=t+2*i+1+1 by omega,run,run]
  by_cases h : badPair d t i
  · rw [if_pos h]
    unfold badPair at h
    rw [← h]
    exact normSq_nstep_same _ _
  · rw [if_neg h,one_mul]
    exact (normSq_nstep _ _).trans (normSq_nstep _ _)

theorem pair_count_bound (d : ℕ→Bool) (t i : ℕ) :
    normSq (run d (t+2*i)) ≤ normSq (run d t) * q^(count (badPair d t) i) := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    refine (pair_contraction d t i).trans ?_
    by_cases h : badPair d t i
    · rw [if_pos h,count,if_pos h,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left ih q_pos.le]
    · rw [if_neg h,one_mul,count,if_neg h,Nat.add_zero]
      exact ih

theorem defect_pair_limit (d : ℕ→Bool) (t : ℕ)
    (h : ∀ N, ∃ i≥N, badPair d t i) :
    Tendsto (fun i : ℕ => normSq (run d (t+2*i))) atTop (𝓝 0) := by
  have hC := count_unbounded h
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).comp hC
  have htop : Tendsto (fun i : ℕ => normSq (run d t)*q^(count (badPair d t) i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hp.const_mul (normSq (run d t))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds htop (fun _ => normSq_nonneg _) (pair_count_bound d t)

theorem defect_limit (d : ℕ→Bool)
    (h : ¬ ∃ t, ∀ n≥t, d (n+1) ≠ d n) :
    Tendsto (fun n => normSq (run d n)) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := defect_parity h
  have hp := defect_pair_limit d t ht
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (normSq_nonneg _)
  · intro u hu
    obtain ⟨i,hi⟩ := (hp.eventually (gt_mem_nhds hu)).exists
    exact eventually_atTop.2 ⟨t+2*i,fun n hn => (normSq_run_anti d hn).trans_lt hi⟩

theorem defect_first (d : ℕ→Bool)
    (h : ¬ ∃ t, ∀ n≥t, d (n+1) ≠ d n) :
    Tendsto (fun n => (run d n).1) atTop (𝓝 0) := by
  have H := defect_limit d h
  apply tendsto_order.2
  constructor
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans (run_pos d n).1
  · intro u hu
    filter_upwards [H.eventually (gt_mem_nhds (sq_pos_of_pos hu))] with n hn
    change (run d n).1^2+(run d n).2^2 < u^2 at hn
    nlinarith [sq_nonneg (run d n).2,(run_pos d n).1]

end CSS
