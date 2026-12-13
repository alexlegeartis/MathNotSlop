import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def scaleL (x : ℕ) : ℝ := Real.log (Real.log (x:ℝ))
noncomputable def primeHarm (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, (1:ℝ)/p
def PrimeHarmonicMertens : Prop :=
  ∃ c : ℝ, Tendsto (fun n => primeHarm n - scaleL n) atTop (𝓝 c)

theorem scaleL_atTop : Tendsto scaleL atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem moving_prime_harmonic_mertens
    (lo hi : ℕ → ℕ) (hlo : Tendsto lo atTop atTop) (hhi : Tendsto hi atTop atTop)
    (hloL : Tendsto (fun x => scaleL (lo x) / scaleL x) atTop (𝓝 0))
    (hhiL : Tendsto (fun x => scaleL (hi x) / scaleL x) atTop (𝓝 1))
    (hm : PrimeHarmonicMertens) :
    Tendsto (fun x => (primeHarm (hi x) - primeHarm (lo x))/scaleL x) atTop (𝓝 1) := by
  obtain ⟨c,hc⟩ := hm
  have H := ((hc.comp hhi).sub (hc.comp hlo)).mul scaleL_atTop.inv_tendsto_atTop
  rw [sub_self,mul_zero] at H
  have S := (hhiL.sub hloL).add H
  simp only [sub_zero,add_zero] at S
  refine S.congr' ?_
  exact Eventually.of_forall fun x => by
    change scaleL (hi x)/scaleL x - scaleL (lo x)/scaleL x +
      ((primeHarm (hi x)-scaleL (hi x)) - (primeHarm (lo x)-scaleL (lo x))) / scaleL x = _
    ring

#print axioms moving_prime_harmonic_mertens
end OSP.Erdos413
