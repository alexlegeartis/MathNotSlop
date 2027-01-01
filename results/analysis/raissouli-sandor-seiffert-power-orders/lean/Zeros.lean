import Mathlib.Analysis.Analytic.IsolatedZeros
open Set Filter
namespace Stationary
lemma finite_zeros {f : ℝ → ℝ} {U K : Set ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hu : IsPreconnected U)
    (hne : ∃ t ∈ U, f t ≠ 0) (hk : IsCompact K) (hku : K ⊆ U) :
    {x | x ∈ K ∧ f x = 0}.Finite := by
  obtain ⟨t, ht, hne⟩ := hne
  have he := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hu).resolve_left
    (fun h => hne (h ht))
  have hs : {x | f x ≠ 0} ∈ codiscreteWithin K := (codiscreteWithin_mono hku) he
  exact (hk.finite_sdiff_of_mem_codiscreteWithin hs).subset
    (fun _ hx => ⟨hx.1, fun h => h hx.2⟩)
end Stationary
