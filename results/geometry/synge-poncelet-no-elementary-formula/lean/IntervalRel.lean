import Differential
import FullGeometry
open Filter Topology Polynomial
open scoped BigOperators
namespace Synge
noncomputable section
lemma poly_analytic (p : ℂ[X]) (a : ℂ) : AnalyticAt ℂ (fun z => p.eval z) a := by
  have he : (fun z => p.eval z) = fun z => ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i*z^i :=
    funext fun z => eval_eq_sum_range z
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i hi
  fun_prop
lemma iter_analytic {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a) (n : ℕ) :
    AnalyticAt ℂ ((deriv^[n]) f) a := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv
def polyRel (r : ℕ) (s : Finset (Fin (r+1) → ℕ)) (p : (Fin (r+1) → ℕ) → ℂ[X]) (z : ℂ) : ℂ :=
  ∑ e ∈ s, (p e).eval z * ∏ i : Fin (r+1), ((deriv^[i.val]) Xgerm z)^(e i)
lemma polyRel_analytic {a : ℂ} (ha : AnalyticAt ℂ Xgerm a) (r s p) :
    AnalyticAt ℂ (polyRel r s p) a := by
  unfold polyRel
  apply Finset.analyticAt_fun_sum
  intro e he
  apply (poly_analytic (p e) a).mul
  apply Finset.analyticAt_fun_prod
  intro i hi
  exact (iter_analytic ha i.val).pow _
lemma real_deleted_tendsto (a : ℝ) :
    Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] a) (𝓝[≠] (a:ℂ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change (x:ℂ)≠(a:ℂ)
  exact fun H => (show x≠a from hx) (Complex.ofReal_injective H)
lemma real_frequently {a : ℝ} {F : ℂ → Prop}
    (h : ∃ᶠ (u:ℝ) in 𝓝[≠] a, F (u:ℂ)) : ∃ᶠ z in 𝓝[≠] (a:ℂ), F z := by
  intro H
  exact h ((real_deleted_tendsto a).eventually H)
lemma good_iff (z : ℝ) : Good z ↔ z ∈ Set.Ioo (-Real.pi/6) (Real.pi/3) := by
  unfold Good ph
  simp only [pow_zero,one_mul,Set.mem_Ioo]
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
lemma ra_poly (p : ℂ[X]) : RA (fun z => p.eval z) := by
  refine ⟨p,1,by simp,Eventually.of_forall ?_⟩
  intro z; simp
lemma nonzero_poly_germ {p : ℂ[X]} (hp : p≠0) :
    ¬ (fun z => p.eval z) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => 0) := by
  intro he
  have H := propagate (fun z => (poly_analytic p z).meromorphicAt)
    (fun z => MeromorphicAt.const 0 z) he
  apply hp
  apply Polynomial.funext
  intro z
  simpa only [eval_zero] using tendsto_nhds_unique_of_eventuallyEq
    ((poly_analytic p z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_const (x:=z) (y:=(0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds) (H z)
/-- A nonzero polynomial differential relation cannot hold on any nonempty real
    subinterval, even away from the equilateral triangle. Clearing the finitely
    many denominators reduces a rational-coefficient relation to this case. -/
theorem no_poly_relation_interval (DHR : DHRInput) (changeD : ChangeDerivationInput)
    (arith : DAArithmeticInput) (r : ℕ) (s : Finset (Fin (r+1) → ℕ))
    (p : (Fin (r+1) → ℕ) → ℂ[X]) (hn : ∃ e∈s, p e≠0)
    (a : ℝ) (ha : Good a) (he : ∀ᶠ (u:ℝ) in 𝓝[≠] a, polyRel r s p (u:ℂ)=0) : False := by
  let U := (fun u : ℝ => (u:ℂ)) '' Set.Ioo (-Real.pi/6) (Real.pi/3)
  have hU : IsPreconnected U := isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  have hAna : AnalyticOnNhd ℂ (polyRel r s p) U := by
    rintro z ⟨u,hu,rfl⟩
    exact polyRel_analytic (X_analytic_real ((good_iff u).2 hu)) r s p
  have haz : (a:ℂ) ∈ U := ⟨a,(good_iff a).1 ha,rfl⟩
  have hfre : ∃ᶠ z in 𝓝[≠] (a:ℂ), polyRel r s p z=0 := real_frequently he.frequently
  have hzero := hAna.eqOn_zero_of_preconnected_of_frequently_eq_zero hU haz hfre
  have hI : Set.Ioo (-Real.pi/6) (Real.pi/3) ∈ 𝓝 (0:ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by positivity)
  have hzR : ∀ᶠ (u:ℝ) in 𝓝[≠] (0:ℝ), polyRel r s p (u:ℂ)=0 := by
    filter_upwards [nhdsWithin_le_nhds hI] with u hu
    exact hzero (show (u:ℂ)∈U from ⟨u,hu,rfl⟩)
  have hzC : ∃ᶠ z in 𝓝[≠] (0:ℂ), polyRel r s p z=0 := by
    simpa only [Complex.ofReal_zero] using (real_frequently (a:=0) (F:=fun z => polyRel r s p z=0) hzR.frequently)
  have hA := polyRel_analytic Xgerm_analytic r s p
  have hEq : polyRel r s p =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    apply hA.frequently_zero_iff_eventually_zero.1
    simpa only [Complex.ofReal_zero] using hzC
  apply noDA_Xgerm DHR changeD arith
  refine ⟨r,s,fun e z => (p e).eval z,fun e _ => ra_poly _,?_,?_⟩
  · obtain ⟨e,he,hne⟩ := hn
    exact ⟨e,he,nonzero_poly_germ hne⟩
  · exact hEq.filter_mono nhdsWithin_le_nhds
end
end Synge
