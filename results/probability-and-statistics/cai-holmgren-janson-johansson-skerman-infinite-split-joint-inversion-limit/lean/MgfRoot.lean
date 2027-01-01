import Setup
import MgfStep
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

lemma polynomial_exp {δ y:ℝ} (hd:0<δ) (hy:0≤y):y^2*Real.exp (δ*y/2)≤(16/δ^2)*Real.exp (δ*y):=by
  have H:=Real.add_one_le_exp (δ*y/4)
  have H0:0≤δ*y/4:=by positivity
  have H1:δ*y/4≤Real.exp (δ*y/4):=by linarith
  have H2:=pow_le_pow_left₀ H0 H1 2
  rw [←Real.exp_nat_mul] at H2
  norm_num at H2
  have H3:y^2≤(16/δ^2)*Real.exp (δ*y/2):=by
    have HH : (δ*y/4)^2 ≤ Real.exp (δ*y/2) := by
      rwa [show 2*(δ*y/4)=δ*y/2 by ring] at H2
    rw [show (16/δ^2)*Real.exp (δ*y/2) = Real.exp (δ*y/2)*16/δ^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    nlinarith
  calc
    _ ≤ ((16/δ^2)*Real.exp (δ*y/2))*Real.exp (δ*y/2) := mul_le_mul_of_nonneg_right H3 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

def rootExponent {d:ℕ} (b:RootSpace→E d) (m:ℕ) (K:ℝ) (t:E d) (r:RootSpace):ℝ:=
  ⟪t,b r⟫_ℝ - K*‖t‖^2*(1-coeffEnergy (A m) r)

lemma energy_le_one (m:ℕ) (r:RootSpace):coeffEnergy (A m) r≤1:=
  (A_energy_bound m r).trans (pow_le_one₀ (fraction_nonneg m) (fraction_le_one m))

lemma root_mgf_bound {d:ℕ} {a:ℝ} (ha:admissible a) (R:RootData a) {b:ℕ→RootSpace→E d}
    (hb:∀ m,L2OK R.μ (b m)) (hc:∀ m,(∫ r,b m r ∂R.μ)=0)
    (hexp:∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ m,Integrable (fun r=>Real.exp (δ*‖b m r‖)) R.μ ∧ (∫ r,Real.exp (δ*‖b m r‖) ∂R.μ)≤C):
    ∃ K ε:ℝ,0<K ∧ 0<ε ∧ ∀ m (t:E d),‖t‖≤ε→
      Integrable (fun r=>Real.exp (rootExponent (b m) m K t r)) R.μ ∧
      (∫ r,Real.exp (rootExponent (b m) m K t r) ∂R.μ)≤1:=by
  obtain ⟨δ,C,hδ,hC,hexp⟩:=hexp
  obtain ⟨κ,hκ0,hκ1,hκ⟩:=uniform_energy ha R
  let L:ℝ:=(16/δ^2)*Real.exp δ
  have hL:0<L:=by unfold L; positivity
  have hgap:0<1-κ^2:=sub_pos.mpr (pow_lt_one₀ hκ0 hκ1 (by decide : (2:ℕ)≠0))
  let K:ℝ:=(L*C+1)/(1-κ^2)
  have hK:0<K:=div_pos (by nlinarith [mul_nonneg hL.le hC]) hgap
  let ε:=min (δ/2) K⁻¹
  have he:0<ε:=lt_min (by positivity) (inv_pos.mpr hK)
  refine ⟨K,ε,hK,he,?_⟩
  intro m t ht
  have htδ:‖t‖≤δ/2:=ht.trans (min_le_left _ _)
  have htK:K*‖t‖≤1:=by
    have H:=mul_le_mul_of_nonneg_left (ht.trans (min_le_right (δ/2) K⁻¹)) hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at H
  let Q:=rootExponent (b m) m K t
  let rem:=fun r:RootSpace=>‖t‖^2*L*Real.exp (δ*‖b m r‖)
  have hi:=int_of_L2 (hb m)
  have hI:Integrable (fun r=>⟪t,b m r⟫_ℝ) R.μ:=(innerSL ℝ t).integrable_comp hi
  have hE:Integrable (fun r=>K*‖t‖^2*(1-coeffEnergy (A m) r)) R.μ:=((integrable_const (1:ℝ)).sub (coeff_A R m).energy_int).const_mul _
  have hQ:Integrable Q R.μ:=hI.sub hE
  have hR:Integrable rem R.μ:=((hexp m).1.const_mul _)
  have hrem:∀ r,Q r^2*Real.exp |Q r|≤rem r:=by
    intro r
    let x:=‖b m r‖
    have hx:0≤x:=norm_nonneg _
    have hs:0≤1-coeffEnergy (A m) r:=sub_nonneg.mpr (energy_le_one m r)
    have hs1:1-coeffEnergy (A m) r≤1:=by linarith [A_energy_nonneg m r]
    have hB:0≤K*‖t‖^2*(1-coeffEnergy (A m) r):=by positivity
    have hB1:K*‖t‖^2*(1-coeffEnergy (A m) r)≤‖t‖:=by
      calc
        _ ≤ K*‖t‖^2*1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = (K*‖t‖)*‖t‖ := by ring
        _ ≤ 1*‖t‖ := mul_le_mul_of_nonneg_right htK (norm_nonneg _)
        _ = _ := one_mul _
    have hin:|⟪t,b m r⟫_ℝ|≤‖t‖*x:=by simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜:=ℝ) t (b m r))
    have hQabs:|Q r|≤‖t‖*(x+1):=by
      unfold Q rootExponent
      have H:=abs_sub_le (⟪t,b m r⟫_ℝ) (0:ℝ) (K*‖t‖^2*(1-coeffEnergy (A m) r))
      simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hB] at H
      linarith
    have hQ2:Q r^2≤‖t‖^2*(x+1)^2:=by
      have H:=pow_le_pow_left₀ (abs_nonneg _) hQabs 2
      rw [sq_abs,mul_pow] at H; exact H
    have heQ:Real.exp |Q r|≤Real.exp (δ*(x+1)/2):=Real.exp_le_exp.mpr (hQabs.trans (by nlinarith [mul_le_mul_of_nonneg_right htδ (show 0≤x+1 by positivity)]))
    calc
      _ ≤ (‖t‖^2*(x+1)^2)*Real.exp (δ*(x+1)/2) := mul_le_mul hQ2 heQ (Real.exp_pos _).le (by positivity)
      _ = ‖t‖^2*((x+1)^2*Real.exp (δ*(x+1)/2)) := by ring
      _ ≤ ‖t‖^2*((16/δ^2)*Real.exp (δ*(x+1))) := mul_le_mul_of_nonneg_left (polynomial_exp hδ (by positivity)) (sq_nonneg _)
      _ = rem r := by unfold rem L; rw [show δ*(x+1)=δ+δ*x by ring,Real.exp_add]; change ‖t‖^2 * (16 / δ^2 * (Real.exp δ * Real.exp (δ * x))) = _; unfold x; ring
  have hmeanI:(∫ r,⟪t,b m r⟫_ℝ ∂R.μ)=0:=by
    change (∫ r,innerSL ℝ t (b m r) ∂R.μ)=0
    rw [(innerSL ℝ t).integral_comp_comm hi,hc m,map_zero]
  have hmeanQ:(∫ r,Q r ∂R.μ)= -K*‖t‖^2*(1-(∫ r,coeffEnergy (A m) r ∂R.μ)):=by
    unfold Q rootExponent
    rw [integral_sub hI hE,hmeanI,integral_const_mul,integral_sub (integrable_const _) (coeff_A R m).energy_int,integral_const]
    simp only [probReal_univ,one_smul,zero_sub]; ring
  have hmeanR:(∫ r,rem r ∂R.μ)≤‖t‖^2*L*C:=by
    unfold rem; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hexp m).2 (by positivity)
  have hKC:K*(1-κ^2)=L*C+1:=div_mul_cancel₀ _ hgap.ne'
  have Hgap:=mul_le_mul_of_nonneg_left (sub_le_sub_left (hκ m) 1) (show 0≤K*‖t‖^2 by positivity)
  apply mgf_center_step hQ hR (Eventually.of_forall hrem)
  rw [hmeanQ]
  nlinarith [mul_le_mul_of_nonneg_right (show L*C≤K*(1-κ^2) by linarith) (sq_nonneg ‖t‖)]
end SplitLimit
