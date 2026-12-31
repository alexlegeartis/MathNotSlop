import Sequence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
open Filter Set
open scoped Topology
noncomputable section
namespace QB


-- The exact trace gives the divergence of its difference quotients.
theorem trace_ratio_diverges {f : ℝ→ℝ} {t : ℕ→ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hI : ∀ j, t j∈Ioo (0:ℝ) 1) (hft : ∀ j, f (t j)=Real.sqrt (t j)) :
    Tendsto (fun j=>f (t j)/t j) atTop atTop := by
  have h0 : Tendsto (fun j=>Real.sqrt (t j)) atTop (𝓝 0) := by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hpos : ∀ j, 0 < Real.sqrt (t j) := fun j=>Real.sqrt_pos.2 (hI j).1
  have h1 : Tendsto (fun j=>Real.sqrt (t j)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall hpos⟩
  apply (tendsto_inv_nhdsGT_zero.comp h1).congr'
  refine Eventually.of_forall fun j=>?_ 
  change (Real.sqrt (t j))⁻¹ = f (t j)/t j
  rw [hft]
  field_simp [(hpos j).ne',(hI j).1.ne']
  nlinarith [Real.sq_sqrt (hI j).1.le]

-- The actual real trace rules out a finite right derivative.
theorem trace_nondifferentiable {f : ℝ→ℝ} {t : ℕ→ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hI : ∀ j, t j∈Ioo (0:ℝ) 1) (hf0 : f 0=0) (hft : ∀ j, f (t j)=Real.sqrt (t j)) :
    ¬DifferentiableWithinAt ℝ f I 0 := by
  intro h
  have hd := h.hasDerivWithinAt
  have ht' : Tendsto t atTop (𝓝[I \ {0}] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun j=>⟨⟨(hI j).1.le,(hI j).2.le⟩,by simpa using (hI j).1.ne'⟩)⟩
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht'
  have hsqrt : Tendsto (fun j=>Real.sqrt (t j)) atTop (𝓝 0) := by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hm := hs.mul hsqrt
  have he : ∀ j, (slope f 0 (t j))*Real.sqrt (t j)=1 := by
    intro j
    rw [slope_def_field,hft,hf0,sub_zero,sub_zero]
    have hp : 0<t j := (hI j).1
    field_simp [hp.ne']
    nlinarith [Real.sq_sqrt hp.le]
  have H : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,he] using hm
  have hbad : (1:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds H
  norm_num at hbad

-- Stronger than absence of a complex analytic germ: not even a complex-
-- differentiable extension at zero can agree on the real interval near zero.
theorem trace_no_complex_extension {f : ℝ→ℝ} {t : ℕ→ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hI : ∀ j, t j∈Ioo (0:ℝ) 1) (hf0 : f 0=0) (hft : ∀ j, f (t j)=Real.sqrt (t j)) :
    ¬∃ (R : ℝ) (G : ℂ→ℂ), 0 < R ∧ DifferentiableAt ℂ G 0 ∧
          ∀ x∈I, x < R → G (x:ℂ)=(f x:ℂ) := by
  rintro ⟨R,G,hR,hG,hagree⟩
  have hd := hG.hasDerivAt
  have hG0 : G 0=0 := by simpa [hf0] using hagree 0 (by simp [I]) hR
  have hz : Tendsto (fun j=>(t j:ℂ)) atTop (𝓝 0) := by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hz' : Tendsto (fun j=>(t j:ℂ)) atTop (𝓝[≠] (0:ℂ)) := tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall (fun j=>by simpa using (hI j).1.ne')⟩
  have hs := hd.tendsto_slope.comp hz'
  have hsqrt : Tendsto (fun j=>(Real.sqrt (t j):ℂ)) atTop (𝓝 0) := by
    have H : Tendsto (fun j=>Real.sqrt (t j)) atTop (𝓝 0) := by simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have hm := hs.mul hsqrt
  have he : ∀ᶠ j in atTop, (slope G 0 (t j:ℂ))*((Real.sqrt (t j):ℂ))=1 := by
    filter_upwards [ht.eventually_lt_const hR] with j hj
    have hp : 0<t j := (hI j).1
    rw [slope_def_field,hagree _ ⟨hp.le,(hI j).2.le⟩ hj,hft,hG0,sub_zero,sub_zero]
    have hn : (t j:ℂ)≠0 := by exact_mod_cast hp.ne'
    field_simp [hn]
    exact_mod_cast (Real.sq_sqrt hp.le)
  have hm' : Tendsto (fun j=>(slope G 0 (t j:ℂ))*((Real.sqrt (t j):ℂ))) atTop (𝓝 0) := by simpa using hm
  have H : Tendsto (fun _ : ℕ=>(1:ℂ)) atTop (𝓝 0) := hm'.congr' he
  have hbad : (1:ℂ)=0 := tendsto_nhds_unique tendsto_const_nhds H
  norm_num at hbad

end QB
