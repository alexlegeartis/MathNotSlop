import Harmonic
import RVCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter Set Topology Function
namespace Dar
noncomputable section
def sol (ψ : ℝ→ℝ) (x : ℝ) := factor ψ x/x
lemma K_div_sum {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) {x : ℝ} (hx : 0<x) :
    HasSum (fun n=>g (jump x n)/jump x n) (K g x/x) := by
  have H := (K_summable hg hx).hasSum.mul_right (1/x)
  have E : (fun i : ℕ=>wt x i*g (jump x i)*(1/x)) = (fun n=>g (jump x n)/jump x n) := by
    funext n
    rw [wt_eq hx]
    field_simp [hx.ne',(jump_pos hx n).ne']
    <;> ring
  rw [E] at H
  change HasSum (fun n=>g (jump x n)/jump x n) (K g x*(1/x)) at H
  simpa only [one_div,div_eq_mul_inv,one_mul] using! H
lemma jump_shift (x : ℝ) (n : ℕ) : jump (x+1) n=jump x (n+1) := by unfold jump; push_cast; ring
lemma sol_sum {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) {x : ℝ} (hx : 0<x) :
    HasSum (fun n=>sol ψ (jump x n)) (sol ψ x) := by
  have H := K_div_sum (factor_bound hp hc hb) hx
  rw [factor_harmonic hp hc hb hx] at H
  exact H
lemma sol_equation {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) : Equation (sol ψ) := by
  intro x hx
  have H := sol_sum hp hc hb hx
  have H' := sol_sum hp hc hb (show 0<x+1 by linarith)
  have E := H.summable.tsum_eq_zero_add
  rw [H.tsum_eq] at E
  have H0 : sol ψ (jump x 0)=sol ψ (x*(x+1)) := by simp [jump]
  have HT : (∑' n : ℕ, sol ψ (jump x (n+1)))=sol ψ (x+1) := by
    rw [←H'.tsum_eq]
    exact tsum_congr fun n=>congrArg (sol ψ) (jump_shift x n).symm
  rw [H0,HT] at E
  linarith
lemma sol_cont {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) : ContinuousOn (sol ψ) (Ioi 0) :=
  (factor_cont hp hc hb).div continuous_id.continuousOn fun x hx=>(show 0<x from hx).ne'
lemma profile_bounds {ψ : ℝ→ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ) (hpos : ∀ s,0<ψ s) :
    ∃ B m : ℝ, 0<m ∧ (∀ s, m≤ψ s) ∧ (∀ s,|ψ s|≤B) := by
  have H := hp.compact_of_continuous one_ne_zero hc
  obtain ⟨m,hm⟩ := H.exists_isLeast (range_nonempty ψ)
  rcases hm.1 with ⟨s,hs⟩
  have hm0 : 0<m := hs ▸ hpos s
  obtain ⟨B,hB⟩ := H.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨B,m,hm0,fun t=>hm.2 (mem_range_self t),fun t=>by simpa [Real.norm_eq_abs] using hB (ψ t) (mem_range_self t)⟩
lemma phase_shift {c : ℝ} (hc : 0<c) :
    Tendsto (fun x=>phase (c*x)-phase x) atTop (𝓝 0) := by
  have H : Tendsto (fun x : ℝ=>Real.log c/Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)
  have H' : Tendsto (fun x : ℝ=>1+Real.log c/Real.log x) atTop (𝓝 1) := by simpa using H.const_add 1
  have L : Tendsto (fun x : ℝ=>Real.log (1+Real.log c/Real.log x)/Real.log 2) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp H').div_const (Real.log 2))
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2/c)] with x hx hcx
  have hx0 : 0<x := by linarith
  have hy : 2≤c*x := by nlinarith [(div_le_iff₀ hc).mp hcx]
  have hlx : 0<Real.log x := Real.log_pos (by linarith)
  have hly : 0<Real.log (c*x) := Real.log_pos (by linarith)
  rw [phase_eq hx,phase_eq hy,←sub_div,←Real.log_div hly.ne' hlx.ne',Real.log_mul hc.ne' hx0.ne']
  congr 2
  field_simp [hlx.ne']; ring
lemma seed_shift {ψ : ℝ→ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ) {c : ℝ} (h : 0<c) :
    Tendsto (fun x=>seed ψ (c*x)-seed ψ x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp (PeriodSupport.period_uc hp hc) ε hε
  have H := Metric.tendsto_nhds.mp (phase_shift h) δ hd
  filter_upwards [H] with x hx
  rw [Real.dist_eq,sub_zero] at hx ⊢
  have Hx := hδ (show dist (phase (c*x)) (phase x)<δ from by rwa [Real.dist_eq])
  rw [Real.dist_eq] at Hx
  exact Hx
lemma factor_shift {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) {c : ℝ} (h : 0<c) :
    Tendsto (fun x=>factor ψ (c*x)-factor ψ x) atTop (𝓝 0) := by
  have H := factor_profile hp hc hb
  have H' := H.comp (tendsto_id.const_mul_atTop h)
  have H'' := (H'.add (seed_shift hp hc h)).sub H
  convert H'' using 1
  · funext x; simp only [Function.comp_def,id_eq]; ring
  · simp
lemma sol_rv {ψ : ℝ→ℝ} {B m : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) (hm0 : 0<m) (hm : ∀ s,m≤ψ s) :
    RV (sol ψ) (-1) := by
  intro c hc0
  have hf := factor_lower hp hc hb hm
  have H : Tendsto (fun x=>factor ψ (c*x)/factor ψ x-1) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε=>?_
    have H := Metric.tendsto_nhds.mp (factor_shift hp hc hb hc0) (ε*m) (mul_pos hε hm0)
    filter_upwards [H,eventually_gt_atTop (0:ℝ)] with x hx hxp
    have Hx := hf x hxp
    have hfx : 0<factor ψ x := hm0.trans_le Hx
    rw [Real.dist_eq,sub_zero] at hx ⊢
    rw [show factor ψ (c*x)/factor ψ x-1=(factor ψ (c*x)-factor ψ x)/factor ψ x by field_simp]
    rw [abs_div,abs_of_pos hfx]
    exact (div_lt_iff₀ hfx).mpr (hx.trans_le (mul_le_mul_of_nonneg_left Hx hε.le))
  have J : Tendsto (fun x=>factor ψ (c*x)/factor ψ x) atTop (𝓝 1) := by
    have J := H.add_const 1
    simpa only [sub_add_cancel,zero_add] using J
  have L := J.const_mul (1/c)
  rw [mul_one,one_div,←Real.rpow_neg_one] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold sol
  rw [Real.rpow_neg_one]
  field_simp [hx.ne',hc0.ne',(hm0.trans_le (hf x hx)).ne']
  <;> ring
lemma arg_seq_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ=>Real.exp ((2:ℝ)^n*(2:ℝ)^s)) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const (Real.rpow_pos_of_pos (by norm_num) _))
lemma arg_seq_phase (s : ℝ) (n : ℕ) (h : 2≤Real.exp ((2:ℝ)^n*(2:ℝ)^s)) :
    phase (Real.exp ((2:ℝ)^n*(2:ℝ)^s))=s+n := by
  rw [phase_eq h,Real.log_exp,Real.log_mul (pow_ne_zero _ (by norm_num)) (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.log_pow,Real.log_rpow (by norm_num)]
  field_simp [log_two_pos.ne']; ring
lemma factor_values {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) (s : ℝ) :
    Tendsto (fun n : ℕ=>factor ψ (Real.exp ((2:ℝ)^n*(2:ℝ)^s))) atTop (𝓝 (ψ s)) := by
  let x := fun n : ℕ=>Real.exp ((2:ℝ)^n*(2:ℝ)^s)
  have H := (factor_profile hp hc hb).comp (arg_seq_tendsto s)
  have H' : Tendsto (fun n=>seed ψ (x n)) atTop (𝓝 (ψ s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(arg_seq_tendsto s).eventually (eventually_ge_atTop (2:ℝ))] with n hn
    unfold seed x
    rw [arg_seq_phase s n hn]
    simpa using ((hp.nat_mul n) s).symm
  have J := H.add H'
  simpa only [Function.comp_def,sub_add_cancel,zero_add,x] using J
lemma sol_nonreciprocal {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) (hn : ∃ s t, ψ s≠ψ t) :
    ¬∃ c : ℝ,∀ x>0,sol ψ x=c/x := by
  rintro ⟨c,hc'⟩
  have H (s : ℝ) : ψ s=c := by
    apply tendsto_nhds_unique (factor_values hp hc hb s)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n=>?_)
    have hx : 0<Real.exp ((2:ℝ)^n*(2:ℝ)^s) := Real.exp_pos _
    exact (div_left_inj' hx.ne').mp (hc' _ hx).symm
  obtain ⟨s,t,hn⟩ := hn
  exact hn ((H s).trans (H t).symm)
/-- Actual positive continuous solution with the claimed periodic log-log asymptotic profile. -/
theorem construction (ψ : ℝ→ℝ) (hp : Function.Periodic ψ 1) (hc : Continuous ψ) (hpos : ∀ s,0<ψ s) :
    ∃ f : ℝ→ℝ, Positive f ∧ ContinuousOn f (Ioi 0) ∧ Equation f ∧ RV f (-1) ∧
      Tendsto (fun x=>x*f x-ψ (Real.log (Real.log x)/Real.log 2)) atTop (𝓝 0) ∧
      ((∃ s t,ψ s≠ψ t)→¬∃ c : ℝ,∀ x>0,f x=c/x) := by
  obtain ⟨B,m,hm0,hm,hb⟩ := profile_bounds hp hc hpos
  refine ⟨sol ψ,fun x hx=>div_pos (hm0.trans_le (factor_lower hp hc hb hm x hx)) hx,
    sol_cont hp hc hb,sol_equation hp hc hb,sol_rv hp hc hb hm0 hm,?_,sol_nonreciprocal hp hc hb⟩
  refine (factor_profile hp hc hb).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  unfold seed sol
  rw [phase_eq hx]
  have hx0 : x≠0 := by linarith
  field_simp
end
end Dar
