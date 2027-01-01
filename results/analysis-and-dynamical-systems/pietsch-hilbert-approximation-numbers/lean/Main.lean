import Sharp
import Ideal

namespace Pietsch
noncomputable section
open scoped BigOperators
universe u

variable {𝕜 : Type u}[RCLike 𝕜]
variable {X Y : Type u}[NormedAddCommGroup X][NormedSpace 𝕜 X]
  [NormedAddCommGroup Y][NormedSpace 𝕜 Y]

/-- Every affirmative statement of the pinned note in its literal
operator/sequence model, with the pointwise theorem of Ullrich (earlier
than the note) as a precise known mathematical input. -/
theorem full_comparison (S:X→L[𝕜] Y)(prior:UllrichBound S):
    (∀n:ℕ,(∏ i∈Finset.range n,app S i)≤(n:ℝ)^n*(∏ i∈Finset.range n,hilb S i)) ∧
    (∀n:ℕ,0<n → app S (n-1)≤(n:ℝ)*gm (hilb S) n) ∧
    (∀p q:ℝ,0<p → 0<q → 1/p+1≤1/q → HilbIdeal S q → AppIdeal S p) ∧
    (∀p:ℝ,0<p → HilbIdeal S (qEndpoint p) →
      powerSum (app S) p≤Real.exp (p+1)*(powerSum (hilb S) (qEndpoint p))^(p+1)) ∧
    (∀p:ℝ,0<p → HilbIdeal S (qEndpoint p) →
      quasiNorm (app S) p≤Real.exp (1+1/p)*quasiNorm (hilb S) (qEndpoint p)) ∧
    (∀p:ℝ,0<p → HilbIdeal S (qEndpoint p) →
      quasiNorm (app S) p≤Real.exp 1*quasiNorm (hilb S) (qEndpoint p)) ∧
    (∀α:ℝ,0<α → ∀n:ℕ,app S n≤Real.exp α*((n:ℝ)+1)^(1-α)*weightedMax S α n) ∧
    (∀α:ℝ,0<α → α<1 → ∀n:ℕ,app S n≤weightedMax S α n):=by
  exact ⟨product_comparison S prior,
    fun _ hn=>geometric_mean_bound S prior hn,
    fun _ _ hp hq H M=>pietsch_question_A S prior hp hq H M,
    fun _ hp M=>pinned_endpoint_power S prior hp M,
    fun _ hp M=>pinned_endpoint_quasiNorm S prior hp M,
    fun _ hp M=>endpoint_quasiNorm S prior hp M,
    fun _ hp n=>power_decay S prior hp n,
    fun _ hp hα n=>power_decay_small S prior hp hα n⟩

/-- All sharpness claims in the pinned note follow for the single actual
inclusion J from the exact earlier Hilbert-number formula, with the
approximation lower bound proved here from finite-dimensional compactness. -/
theorem full_sharpness (prior:KnownJHilbert 𝕜):
    ‖J 𝕜‖=1 ∧
    (∀n:ℕ,1/2≤app (J 𝕜) n) ∧
    (∀n:ℕ,hilb (J 𝕜) n=1/((n:ℝ)+1)) ∧
    (∀α β:ℝ,0<α → β<min α 1 → ∀C:ℝ,∃n:ℕ,
      C*((n:ℝ)+1)^(β-α)*weightedMax (J 𝕜) α n<app (J 𝕜) n):=by
  exact ⟨J_norm_eq_one,J_app_half,J_hilbert_exact prior,
    fun _ _ ha hb C=>sharp_loss prior ha hb C⟩

end
end Pietsch

#print axioms Pietsch.product_comparison
#print axioms Pietsch.geometric_mean_bound
#print axioms Pietsch.endpoint_power
#print axioms Pietsch.pietsch_question_A
#print axioms Pietsch.endpoint_quasiNorm
#print axioms Pietsch.pinned_endpoint_quasiNorm
#print axioms Pietsch.pinned_endpoint_power
#print axioms Pietsch.hilb_eq_ratio
#print axioms Pietsch.J_norm_eq_one
#print axioms Pietsch.J_residual_half
#print axioms Pietsch.J_app_half
#print axioms Pietsch.J_hilbert_exact
#print axioms Pietsch.power_decay
#print axioms Pietsch.power_decay_small
#print axioms Pietsch.sharp_loss
#print axioms Pietsch.full_comparison
#print axioms Pietsch.full_sharpness
#check Pietsch.full_comparison
#check Pietsch.full_sharpness
