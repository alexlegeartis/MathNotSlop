import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Topology
namespace CombAux
theorem squeezeFamily (x u : ℕ → ℝ) (l : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (c : ℝ)
    (hu : Tendsto u atTop (𝓝 c)) (hx : ∀ᶠ n in atTop, x n ≤ u n)
    (hl : ∀ b, Tendsto (l b) atTop (𝓝 (v b)))
    (hb : ∀ b, ∀ᶠ n in atTop, l b n ≤ x n)
    (hv : Tendsto v atTop (𝓝 c)) : Tendsto x atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨b, h⟩ := (hv.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hl b).eventually (lt_mem_nhds h), hb b] with n hn hn'
    exact lt_of_lt_of_le hn hn'
  · intro a ha
    filter_upwards [hu.eventually (gt_mem_nhds ha), hx] with n hn hn'
    exact lt_of_le_of_lt hn' hn

theorem block_limit (f : ℕ → ℝ) (c : ℝ) (b : ℕ) (m : ℕ → ℕ)
    (hf : Tendsto (fun k : ℕ => Real.log (f k) / (3*(k:ℝ))) atTop (𝓝 c))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun n : ℕ => 3*(m n:ℝ) / n) atTop (𝓝 (1/((b:ℝ)+3)))) :
    Tendsto (fun n : ℕ => Real.log ((f (m n))^b) / n) atTop
      (𝓝 (c*(1/((b:ℝ)+3))*(b:ℝ))) := by
  apply (((hf.comp hm).mul hr).mul_const (b:ℝ)).congr'
  filter_upwards [hm.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n h k
  have hn : (n:ℝ) ≠ 0 := by positivity
  have hj : (m n:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, Real.log_pow]
  field_simp <;> ring
end CombAux
