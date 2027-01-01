import Germs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
open Filter Topology
theorem taylor_analytic (c : ℝ) :
    ∃ ψ : ℝ → ℝ, AnalyticAt ℝ ψ 0 ∧ ψ 0 = c*(c-1)/2 ∧
      ∀ᶠ y in 𝓝 (0:ℝ), (1+y)^c = 1 + c*y + y^2*ψ y := by
  let f (y : ℝ) := (1+y)^c
  have pos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+x := by
    filter_upwards [eventually_gt_nhds (show (-1:ℝ)<0 by norm_num)] with x hx
    linarith
  have af : AnalyticAt ℝ f 0 := by
    have a : AnalyticAt ℝ (fun x : ℝ => 1+x) 0 := analyticAt_const.add analyticAt_id
    have b : AnalyticAt ℝ (fun x : ℝ => Real.log (1+x)) 0 :=
      (analyticAt_log (by norm_num : (0:ℝ)<1+0)).comp a
    have g : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log (1+x)*c)) 0 :=
      analyticAt_rexp.comp (b.mul analyticAt_const)
    apply g.congr
    filter_upwards [pos] with x hx
    exact (Real.rpow_def_of_pos hx c).symm
  have der (p x : ℝ) (hx : 1+x ≠ 0) :
      HasDerivAt (fun y : ℝ => (1+y)^p) (p*(1+x)^(p-1)) x := by
    simpa using (((hasDerivAt_id' x).const_add (1:ℝ)).rpow_const (p:=p) (.inl hx))
  have d1 : deriv f 0 = c := by simpa [f] using (der c 0 (by norm_num)).deriv
  have ed : deriv f =ᶠ[𝓝 0] fun y => c*(1+y)^(c-1) := by
    filter_upwards [pos] with x hx
    exact (der c x hx.ne').deriv
  have d2 : deriv (deriv f) 0 = c*(c-1) := by
    rw [ed.deriv_eq]
    simpa using ((der (c-1) 0 (by norm_num)).const_mul c).deriv
  obtain ⟨g,hg,e⟩ := af.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨fun y => c*(c-1)/2+y*g y, analyticAt_const.add (analyticAt_id.mul hg), by simp, ?_⟩
  filter_upwards [e] with x hx
  have e0 : f 0 = 1 := by simp [f]
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_succ, iteratedDeriv_zero,
    smul_eq_mul, e0,d1,d2] at hx
  change f x = _
  rw [hx]
  ring
