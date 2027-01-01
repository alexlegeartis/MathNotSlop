import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
open Filter Set
open scoped Topology
namespace InteriorApprox
lemma limit {ψ : ℂ → ℂ} {p : ℂ} {x : ℕ → ℂ} {r : ℕ → ℝ}
    (hd : ∀ z, ‖z‖ < 1 → DifferentiableAt ℂ ψ z)
    (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hfix : ψ p = p) (hdiff : deriv ψ p ≠ 1)
    (hr : Tendsto r atTop (𝓝 1))
    (huniq : ∀ n y, ‖y‖ < 1 → y = (r n : ℂ)*ψ y → y = x n) :
    Tendsto x atTop (𝓝 p) := by
  let f : ℂ → ℂ := fun z => z / ψ z
  have hn : ψ p ≠ 0 := by rw [hfix]; exact hp0
  have hu : ∀ᶠ z in 𝓝 p, ‖z‖ < 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds hp)
  have hv : ∀ᶠ z in 𝓝 p, ψ z ≠ 0 := (hd p hp).continuousAt.eventually_ne hn
  have ha : AnalyticAt ℂ f p := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hu,hv] with z hz hz'
    exact (differentiableAt_id.div (hd z hz) hz')
  have hf : deriv f p ≠ 0 := by
    have H : HasDerivAt f ((1*ψ p-p*deriv ψ p)/(ψ p)^2) p :=
      (hasDerivAt_id' p).fun_div (hd p hp).hasDerivAt hn
    rw [H.deriv,hfix,one_mul]
    apply div_ne_zero _ (pow_ne_zero _ hp0)
    exact sub_ne_zero.mpr (fun e => hdiff (mul_left_cancel₀ hp0 (e.symm.trans (mul_one p).symm)))
  have he := ha.hasStrictDerivAt.map_nhds_eq hf
  have hfp : f p = 1 := by simp [f,hfix,hp0]
  rw [hfp] at he
  have hr' : Tendsto (fun n => (r n : ℂ)) atTop (𝓝 1) := by simpa using hr.ofReal
  refine tendsto_def.mpr ?_
  intro s hs
  have hb : f '' (s ∩ {z : ℂ | ‖z‖ < 1} ∩ {z | ψ z ≠ 0}) ∈ 𝓝 (1:ℂ) := by
    rw [← he]
    exact image_mem_map (inter_mem (inter_mem hs hu) hv)
  filter_upwards [hr' hb] with n hn'
  obtain ⟨y,⟨⟨hys,hy⟩,hne⟩,heq⟩ := hn'
  have hyx := huniq n y hy ((div_eq_iff hne).mp heq)
  change x n ∈ s
  rwa [← hyx]
end InteriorApprox
