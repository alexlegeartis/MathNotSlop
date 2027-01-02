import Euclid
namespace QHyp
open Set Filter
open scoped Topology
noncomputable def rad (t d : ℝ) : ℝ := √((1-d)^2-(t*d)^2)
noncomputable def X (n : ℕ) (t d : ℝ) : V n := v2 n (rad t d) (t*d)
noncomputable def Y (n : ℕ) (t d : ℝ) : V n := v2 n (rad t d) (-(t*d))
theorem sharp_radius {t d : ℝ} (ht : 0<t) (hd : 0<d) (hD : d<1/(1+t)) :
    0<1-d ∧ 0<t*d ∧ t*d<1-d ∧ 0<rad t d ∧ (rad t d)^2=(1-d)^2-(t*d)^2 := by
  have h := (lt_div_iff₀ (by positivity : 0<1+t)).mp hD
  have h1 : 0<t*d := mul_pos ht hd
  have h2 : t*d<1-d := by nlinarith
  have h3 : 0<1-d := h1.trans h2
  have h4 : 0<(1-d)^2-(t*d)^2 := by nlinarith
  exact ⟨h3,h1,h2,Real.sqrt_pos_of_pos h4,Real.sq_sqrt h4.le⟩
theorem sharp_norms (n : ℕ) {t d : ℝ} (ht : 0<t) (hd : 0<d) (hD : d<1/(1+t)) :
    ‖X n t d‖=1-d ∧ ‖Y n t d‖=1-d ∧ ‖X n t d-Y n t d‖=2*t*d := by
  obtain ⟨hR,hp,hq,hr,he⟩ := sharp_radius ht hd hD
  have hX : ‖X n t d‖^2=(1-d)^2 := by rw [X,v2_norm_sq,he]; ring
  have hY : ‖Y n t d‖^2=(1-d)^2 := by rw [Y,v2_norm_sq,he]; ring
  refine ⟨by nlinarith [norm_nonneg (X n t d)],by nlinarith [norm_nonneg (Y n t d)],?_⟩
  have H : ‖X n t d-Y n t d‖^2=(2*t*d)^2 := by rw [X,Y,v2_sub,v2_norm_sq]; ring
  nlinarith [norm_nonneg (X n t d-Y n t d)]
theorem sharp_data (n : ℕ) {t d : ℝ} (ht : 0<t) (hd : 0<d) (hD : d<1/(1+t)) :
    0<deltaB (X n t d) ∧ 0<deltaB (Y n t d) ∧ tRatio (X n t d) (Y n t d)=t := by
  obtain ⟨hx,hy,hl⟩ := sharp_norms n ht hd hD
  unfold tRatio deltaB
  rw [hx,hy,hl,min_self]
  have h : 0<1-(1-d) := by linarith
  refine ⟨h,h,?_⟩
  field_simp [hd.ne', h.ne']
  <;> ring
theorem sharp_half (H : HalfFormula n) {t d : ℝ} (ht : 0<t) (hd : 0<d) (hD : d<1/(1+t)) :
    2*Real.arsinh (t*d/(1-rad t d)) ≤ k deltaB (X n t d) (Y n t d) := by
  obtain ⟨hx,hy,hl⟩ := sharp_data n ht hd hD
  have hx' := hx.trans_le (ball_half (X n t d))
  have hy' := hy.trans_le (ball_half (Y n t d))
  have e1 : deltaH (X n t d)=1-rad t d := by simp [deltaH,X]
  have e2 : deltaH (Y n t d)=1-rad t d := by simp [deltaH,Y]
  rw [e1] at hx'
  have K := half_lower hx hy
  rw [H _ _ (by rwa [e1]) hy',e1,e2, (sharp_norms n ht hd hD).2.2,←pow_two,Real.sqrt_sq hx'.le] at K
  convert K using 2
  congr 1; field_simp [hx'.ne'] <;> ring
theorem rad_cont (t : ℝ) : Continuous (rad t) := by
  unfold rad
  fun_prop
theorem X_cont (n : ℕ) (t : ℝ) : Continuous (X n t) := by
  apply v2_cont (rad_cont t); fun_prop
theorem Y_cont (n : ℕ) (t : ℝ) : Continuous (Y n t) := by
  apply v2_cont (rad_cont t); fun_prop
noncomputable def ratioExt (t d : ℝ) := t/(1+t^2*d/(1-d+rad t d))
theorem ratioExt_zero (t : ℝ) : ratioExt t 0=t := by simp [ratioExt,rad]
theorem ratioExt_cont (t : ℝ) : ContinuousAt (ratioExt t) 0 := by
  unfold ratioExt
  apply continuousAt_const.div
  · apply continuousAt_const.add
    apply ContinuousAt.div _ _ (by simp [rad])
    · fun_prop
    · exact (continuousAt_const.sub continuousAt_id).add (rad_cont t).continuousAt
  · simp [rad]
theorem ratioExt_eq {t d : ℝ} (ht : 0<t) (hd : 0<d) (hD : d<1/(1+t)) :
    t*d/(1-rad t d)=ratioExt t d := by
  obtain ⟨hR,hp,hq,hr,he⟩ := sharp_radius ht hd hD
  have hrR : rad t d<1-d := by nlinarith
  have hsum : 0<1-d+rad t d := add_pos hR hr
  have hs : (1-rad t d)*(1-d+rad t d)=d*(1-d+rad t d)+t^2*d^2 := by nlinarith
  have hden : 0<1+t^2*d/(1-d+rad t d) := by positivity
  have hgap : 0<1-rad t d := by linarith
  have hh : 1-rad t d=d*(1+t^2*d/(1-d+rad t d)) := by
    calc
      _ = ((1-rad t d)*(1-d+rad t d))/(1-d+rad t d) := by
        rw [mul_div_cancel_right₀ _ hsum.ne']
      _ = _ := by rw [hs, add_div, mul_div_cancel_right₀ _ hsum.ne']; ring
  unfold ratioExt
  rw [hh]
  field_simp [hd.ne',hden.ne']
theorem sharp_approx (H : HalfFormula n) {t z b : ℝ} (ht : 0<t) (hb : 0<b)
    (hB : b<1/(1+t)) (hz : z<2*Real.arsinh t) :
    ∃ d ∈ Ioo 0 b, z<k deltaB (X n t d) (Y n t d) := by
  let f := fun d => 2*Real.arsinh (ratioExt t d)
  have hc : ContinuousAt f 0 := continuousAt_const.mul (ratioExt_cont t).arsinh
  have hf : f 0=2*Real.arsinh t := by simp [f,ratioExt_zero]
  have hN : ∀ᶠ d in 𝓝[>] (0:ℝ), z<f d := by
    exact hc.continuousWithinAt (lt_mem_nhds (hf.symm ▸ hz))
  have hb' : ∀ᶠ d in 𝓝[>] (0:ℝ), d<b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)
  obtain ⟨d,hzD,hd,hdb⟩ := (hN.and ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d∈Ioi (0:ℝ) from self_mem_nhdsWithin).and hb')).exists
  have hd' : 0<d := hd
  have hD := hdb.trans hB
  refine ⟨d,⟨hd',hdb⟩,?_⟩
  apply hzD.trans_le
  change 2*Real.arsinh (ratioExt t d) ≤ _
  rw [←ratioExt_eq ht hd' hD]
  exact sharp_half H ht hd' hD
end QHyp
