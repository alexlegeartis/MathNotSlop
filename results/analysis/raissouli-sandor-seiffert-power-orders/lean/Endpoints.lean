import Core
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def kT : ℝ := 2*Real.pi/(8-Real.pi)
def kP : ℝ := 2*Real.pi/(4-Real.pi)

theorem kT_bounds : 9/7<kT ∧ kT<4/3 := by
  have hp := Real.pi_gt_d2
  have hu := Real.pi_lt_d2
  unfold kT
  constructor
  · apply (lt_div_iff₀ (by linarith : 0<8-Real.pi)).2; nlinarith
  · apply (div_lt_iff₀ (by linarith : 0<8-Real.pi)).2; nlinarith

theorem kP_bounds : 2<kP ∧ kP<8 := by
  have hp := Real.pi_gt_d2
  have hu := Real.pi_lt_d2
  unfold kP
  constructor
  · apply (lt_div_iff₀ (by linarith : 0<4-Real.pi)).2; nlinarith
  · apply (div_lt_iff₀ (by linarith : 0<4-Real.pi)).2; nlinarith

theorem rT_bounds : 2<rT ∧ rT<3 := by
  have hk := kT_bounds
  have h1 : 1<kT := by linarith
  have hlog := Real.log_pos h1
  have h2 : kT^2<2 := (pow_lt_pow_left₀ hk.2 (by linarith) (by norm_num : (2:ℕ)≠0)).trans (by norm_num)
  have h3 : 2<kT^3 := (by norm_num : (2:ℝ)<(9/7)^3).trans (pow_lt_pow_left₀ hk.1 (by norm_num) (by norm_num : (3:ℕ)≠0))
  have l2 := Real.strictMonoOn_log (show kT^2∈Ioi 0 from pow_pos (by linarith : 0<kT) _) (by norm_num : (2:ℝ)∈Ioi 0) h2
  have l3 := Real.strictMonoOn_log (by norm_num : (2:ℝ)∈Ioi 0) (show kT^3∈Ioi 0 from pow_pos (by linarith : 0<kT) _) h3
  rw [Real.log_pow] at l2 l3
  change 2<Real.log 2/Real.log kT ∧ Real.log 2/Real.log kT<3
  exact ⟨(lt_div_iff₀ hlog).2 (by simpa using l2),(div_lt_iff₀ hlog).2 (by simpa using l3)⟩

theorem rP_bounds : 1/3<rP ∧ rP<1 := by
  have hk := kP_bounds
  have h1 : 1<kP := by linarith
  have hlog := Real.log_pos h1
  have hlog2 := Real.strictMonoOn_log (by norm_num : (2:ℝ)∈Ioi 0) (show kP∈Ioi 0 from (by linarith : 0<kP)) hk.1
  have hlog8 := Real.strictMonoOn_log (show kP∈Ioi 0 from (by linarith : 0<kP)) (by norm_num : (8:ℝ)∈Ioi 0) hk.2
  rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at hlog8
  change 1/3<Real.log 2/Real.log kP ∧ Real.log 2/Real.log kP<1
  exact ⟨(lt_div_iff₀ hlog).2 (by push_cast at hlog8; linarith),(div_lt_iff₀ hlog).2 (by simpa using hlog2)⟩

theorem endpoint_order {k:ℝ} (hk:1<k) : M (Real.log 2/Real.log k) 1=2/k := by
  have hl := Real.log_pos hk
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [M_at_one (div_pos h2 hl),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have he : Real.log 2*(1-1/(Real.log 2/Real.log k))=Real.log 2-Real.log k := by field_simp
  rw [he,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log (by linarith : 0<k)]

theorem T_one : T 1=4/Real.pi := by rw [T,if_neg one_ne_zero,Real.arctan_one]; ring

theorem P_one : P 1=2/Real.pi := by rw [P,if_neg one_ne_zero,Real.arcsin_one]; ring

theorem lowerG_one : lowerG 1=(4-Real.pi)/Real.pi := by rw [lowerG,P_one]; field_simp [Real.pi_ne_zero]; ring

theorem T_endpoint_eq : M rT 1=g 1 := by
  have hk : 1<kT := by linarith [kT_bounds.1]
  change M (Real.log 2/Real.log kT) 1=g 1
  rw [endpoint_order hk,g,h_at_one]
  unfold kT; field_simp [Real.pi_ne_zero]; ring

theorem P_endpoint_eq : M rP 1=lowerG 1 := by
  have hk : 1<kP := by linarith [kP_bounds.1]
  change M (Real.log 2/Real.log kP) 1=lowerG 1
  rw [endpoint_order hk,lowerG_one]
  unfold kP; field_simp [Real.pi_ne_zero]

theorem T_cont_one : ContinuousAt T 1 := by
  have hc : ContinuousAt (fun t:ℝ => t/Real.arctan t) 1 := continuousAt_id.div Real.continuous_arctan.continuousAt (Real.arctan_pos.2 (by norm_num)).ne'
  exact hc.congr (by filter_upwards [eventually_ne_nhds one_ne_zero] with t ht; simp [T,ht])

theorem lowerG_cont_one : ContinuousAt lowerG 1 := by
  have hc : ContinuousAt (fun t:ℝ => t/Real.arcsin t) 1 := continuousAt_id.div Real.continuous_arcsin.continuousAt (Real.arcsin_pos.2 (by norm_num)).ne'
  have hP : ContinuousAt P 1 := hc.congr (by filter_upwards [eventually_ne_nhds one_ne_zero] with t ht; simp [P,ht])
  unfold lowerG; exact (continuousAt_const.mul hP).sub continuousAt_const

end
end Seiffert
