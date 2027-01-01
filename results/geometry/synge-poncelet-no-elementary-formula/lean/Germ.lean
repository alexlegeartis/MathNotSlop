import Base
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
open Filter Topology
namespace Synge

lemma jet_scale {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w => f (a*w)) 0 = a^n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : deriv (fun w => f (a*w)) =ᶠ[𝓝 (0:ℂ)] fun w => a * deriv f (a*w) := by
      have ht : Tendsto (fun w : ℂ => a*w) (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℂ => a*w) 0 := by fun_prop
        simpa only [mul_zero] using hc.tendsto
      filter_upwards [ht.eventually hf.eventually_analyticAt] with w hw
      have hd : HasDerivAt (fun z : ℂ => a*z) a w := by
        simpa using (hasDerivAt_id' w).const_mul a
      simpa [Function.comp_def,mul_comm] using (hw.differentiableAt.hasDerivAt.comp w hd).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field,ih hf.deriv,pow_succ]
    ring

lemma near_of_deleted {p : ℂ → Prop} {x : ℂ} (hx : p x) (h : ∀ᶠ y in 𝓝[≠] x, p y) :
    ∀ᶠ y in 𝓝 x, p y := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with y hy
  by_cases e : y = x
  · exact e.symm ▸ hx
  exact hy e

theorem propagate {f g : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z)
    (hg : ∀ z, MeromorphicAt g z) {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) :
    ∀ y, f =ᶠ[𝓝[≠] y] g := by
  let S := {y : ℂ | f =ᶠ[𝓝[≠] y] g}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply near_of_deleted (p := fun y => y ∈ S) hz
    have H : ∀ᶠ y in 𝓝[≠] z, ∀ᶠ w in 𝓝 y, f w = g w :=
      eventually_nhdsNE_eventually_nhds_iff.mpr hz
    exact H.mono fun _ hy => hy.filter_mono nhdsWithin_le_nhds
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    apply near_of_deleted (p := fun y => y ∈ Sᶜ) hz
    have hn : ∀ᶠ w in 𝓝[≠] z, f w ≠ g w := by
      exact not_frequently.mp (fun he => hz (((hf z).frequently_eq_iff_eventuallyEq (hg z)).mp he))
    have H := eventually_nhdsNE_eventually_nhds_iff.mpr hn
    filter_upwards [H] with y hy
    intro he
    have he' : ∀ᶠ w in 𝓝[≠] y, f w = g w := he
    obtain ⟨w,hw,hw'⟩ := (he'.and (hy.filter_mono nhdsWithin_le_nhds)).exists
    exact hw' hw
  have cl : IsClopen S := ⟨isOpen_compl_iff.mp hc,ho⟩
  have hu := (isClopen_iff.mp cl).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,h⟩)
  intro y
  show y ∈ S
  rw [hu]
  trivial
end Synge
