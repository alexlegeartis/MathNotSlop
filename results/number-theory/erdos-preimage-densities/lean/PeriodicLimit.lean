import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Topology
namespace ErdosMultiplicity

/-- Uniform asymptotic approximation by convergent profiles implies that the
original density sequence converges. -/
theorem density_from_profiles (A : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (p error : ℕ → ℝ)
    (hP : ∀ d, Tendsto (P d) atTop (𝓝 (p d)))
    (herror : Tendsto error atTop (𝓝 0))
    (hclose : ∀ d, ∀ᶠ n in atTop, dist (A n) (P d n) ≤ error d) :
    ∃ a : ℝ, Tendsto A atTop (𝓝 a) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := ((Metric.tendsto_nhds.mp herror) (ε/4) (by linarith)).exists
  have hd' : error d < ε/4 := (abs_lt.mp (by simpa [Real.dist_eq] using hd)).2
  have hp := Metric.tendsto_nhds.mp (hP d) (ε/4) (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hclose d).and hp)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have h₁ := dist_triangle (A m) (P d m) (A n)
  have h₂ := dist_triangle (P d m) (p d) (A n)
  have h₃ := dist_triangle (p d) (P d n) (A n)
  have hm' := hN m hm
  have hn' := hN n hn
  rw [dist_comm (p d) (P d n), dist_comm (P d n) (A n)] at h₃
  linarith [hm'.1, hm'.2, hn'.1, hn'.2]
#print axioms density_from_profiles
end ErdosMultiplicity
