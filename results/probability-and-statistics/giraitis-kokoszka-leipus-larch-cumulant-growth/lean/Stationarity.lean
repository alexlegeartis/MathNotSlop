import Model
namespace Larch
noncomputable section
open MeasureTheory
lemma stationary_marginal {μ : Measure Ω} {R : ℤ→Ω→ℝ} (hR : ∀ t,Measurable (R t))
    (h : stationary μ R) (t : ℤ) :
    Measure.map (R t) μ=Measure.map (R 0) μ := by
  have H := congrArg (Measure.map (fun x : Ω=>x 0)) (h t)
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_pi_lambda _ (fun j=>hR (j+t))),
      Measure.map_map (measurable_pi_apply 0) (measurable_pi_lambda _ hR)] at H
  simpa [Function.comp_def] using H
lemma stationary_sqmean {μ : Measure Ω} {R : ℤ→Ω→ℝ} (hR : ∀ t,Measurable (R t))
    (h : stationary μ R) (t : ℤ) : (∫ x,(R t x)^2 ∂μ)=(∫ x,(R 0 x)^2 ∂μ) := by
  have hpow : Measurable (fun z : ℝ=>z^2) := measurable_id.pow_const 2
  rw [← integral_map (hR t).aemeasurable hpow.aestronglyMeasurable,
      ← integral_map (hR 0).aemeasurable hpow.aestronglyMeasurable,stationary_marginal hR h t]
theorem stationary_centered_squares {μ : Measure Ω} {R : ℤ→Ω→ℝ}
    (hR : ∀ t,Measurable (R t)) (h : stationary μ R) : stationary μ (Y μ R) := by
  intro t
  let G (z : Ω) : Ω := fun j=>z j^2-∫ x,(R 0 x)^2 ∂μ
  have hg : Measurable G := measurable_pi_lambda _ (fun j=>(measurable_pi_apply j).pow_const 2 |>.sub measurable_const)
  have he (t : ℤ) : (fun x : Ω=>fun j=>Y μ R (j+t) x) =
      G∘(fun x : Ω=>fun j=>R (j+t) x) := by
    funext x j
    simp only [Function.comp_apply,G,Y,center,stationary_sqmean hR h (j+t)]
  have he0 : (fun x : Ω=>fun j=>Y μ R j x) = G∘(fun x : Ω=>fun j=>R j x) := by
    simpa using he 0
  rw [he t,he0,← Measure.map_map hg (measurable_pi_lambda _ (fun j=>hR (j+t))),
      ← Measure.map_map hg (measurable_pi_lambda _ hR),h t]

end
end Larch
#print axioms Larch.stationary_centered_squares
