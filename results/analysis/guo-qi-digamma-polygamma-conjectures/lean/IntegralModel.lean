import Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter Topology MeasureTheory
namespace GuoQi
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The classical Hurwitz zeta integral (DLMF 25.11.1, 25.11.25),
    scaled by z=tx; the second formula uses the parameter t+1. -/
def kernel (p : ℕ) (t z : ℝ) : ℝ := z^(p-1)*Real.exp (-z)/(t*(1-Real.exp (-z/t)))
def bose (t z : ℝ) : ℝ := z^2*Real.exp (-z)/(Real.exp (z/t)-1)
def H (t : ℝ) : ℝ := 2*t^3*R 3 t
structure IntegralInput : Prop where
  scaled : ∀ (p : ℕ) (t : ℝ), 1<p → 0<t →
    IntegrableOn (kernel p t) (Ioi 0) ∧
    (t^(p-1)*S p t = (↑((p-1).factorial):ℝ)⁻¹ * ∫ z in Ioi 0, kernel p t z)
  shifted : ∀ t : ℝ, 0<t → IntegrableOn (bose t) (Ioi 0) ∧ H t = ∫ z in Ioi 0, bose t z

lemma integral_strict {f g : ℝ→ℝ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ z>0, f z < g z) :
    (∫ z in Ioi 0, f z) < ∫ z in Ioi 0, g z := by
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  have he : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun z => g z-f z := ha.mono fun z hz => (sub_pos.mpr (h z hz)).le
  have hi := hg.sub hf
  have P := (setIntegral_pos_iff_support_of_nonneg_ae he hi).2
    (show 0 < volume (Function.support (fun z => g z-f z) ∩ Ioi 0) from by
      apply lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) by simp)
      apply measure_mono; intro z hz; exact ⟨(sub_pos.mpr (h z hz.1)).ne',hz.1⟩)
  rw [integral_sub hg hf] at P
  linarith

lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)

lemma kernel_order {p : ℕ} {a b z : ℝ} (ha : 0<a) (hab : a<b) (hz : 0<z)
    (denom : a*(1-Real.exp (-z/a)) < b*(1-Real.exp (-z/b))) : kernel p b z < kernel p a z := by
  have A : 0<a*(1-Real.exp (-z/a)) := mul_pos ha (sub_pos.mpr (by simpa only [neg_div] using exp_neg_lt_one (div_pos hz ha)))
  exact div_lt_div_of_pos_left (by positivity) A denom

lemma scale_from_kernel (I : IntegralInput) (p : ℕ) (hp : 1<p)
    (mono : ∀ {a b z : ℝ}, 0<a → a<b → 0<z → a*(1-Real.exp (-z/a)) < b*(1-Real.exp (-z/b))) :
    StrictAntiOn (fun t => t^(p-1)*S p t) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hia,ea⟩ := I.scaled p a hp ha
  obtain ⟨hib,eb⟩ := I.scaled p b hp hb
  change b^(p-1)*S p b < a^(p-1)*S p a
  rw [eb,ea]
  exact mul_lt_mul_of_pos_left (integral_strict hib hia (fun z hz => kernel_order ha hab hz (mono ha hab hz))) (by positivity)

lemma H_mono (I : IntegralInput) : StrictMonoOn H (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hia,ea⟩ := I.shifted a ha
  obtain ⟨hib,eb⟩ := I.shifted b hb
  rw [ea,eb]
  apply integral_strict hia hib
  intro z hz
  unfold bose
  have hd : 0 < Real.exp (z/b)-1 := by
    rw [sub_pos,← Real.exp_zero]; exact Real.exp_lt_exp.mpr (div_pos hz hb)
  apply div_lt_div_of_pos_left (by positivity) hd
  apply sub_lt_sub_right
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_left hz ha hab

lemma H_convex (I : IntegralInput)
    (hc : ∀ z>0, ConvexOn ℝ (Ioi 0) (fun t => (Real.exp (z/t)-1)⁻¹)) : ConvexOn ℝ (Ioi 0) H := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 < a*x+b*y := by
    rcases eq_or_lt_of_le ha with e|e
    · have h : b=1 := by linarith
      simpa [← e,h] using (show 0<y from hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)
  obtain ⟨ix,ex⟩ := I.shifted x hx
  obtain ⟨iy,ey⟩ := I.shifted y hy
  obtain ⟨iz,ez⟩ := I.shifted (a*x+b*y) hz
  simp only [smul_eq_mul]
  rw [ez,ex,ey,← integral_const_mul,← integral_const_mul,← integral_add (ix.const_mul a) (iy.const_mul b)]
  apply integral_mono_ae iz ((ix.const_mul a).add (iy.const_mul b))
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
  have Q := (hc z hz).2 hx hy ha hb hab
  simp only [smul_eq_mul] at Q
  unfold bose
  simp only [div_eq_mul_inv]
  calc
    _ ≤ (z^2*Real.exp (-z)) * (a*(Real.exp (z/x)-1)⁻¹+b*(Real.exp (z/y)-1)⁻¹) := mul_le_mul_of_nonneg_left Q (by positivity)
    _ = _ := by simp only [Pi.add_apply]; ring
end
end GuoQi
