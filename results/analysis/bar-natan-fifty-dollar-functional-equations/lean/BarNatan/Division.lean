import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Real-analytic division by a coordinate with a parameter. -/
noncomputable section
open Filter
open scoped Topology NNReal ENNReal

namespace BarNatan

abbrev Plane := ℝ × ℝ
abbrev Fn := Plane → ℝ
abbrev Analytic (f : Fn) := ∀ z, AnalyticAt ℝ f z

namespace Division

private abbrev Term (n : ℕ) := Plane [×n]→L[ℝ] ℝ
private abbrev Series := FormalMultilinearSeries ℝ Plane ℝ

/-- Remove one factor of the second coordinate, expanding in the first slot.
In degree n+1 at most n+1 terms remain. -/
private def cut : (n : ℕ) → Term (n + 1) → Term n
  | 0, p => p.curryLeft (0, 1)
  | n + 1, p => p.curryLeft (0, 1) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cut n (p.curryLeft (1, 0)))).uncurryLeft

private lemma split_first {n : ℕ} (p : Term (n + 1)) (z : Plane) :
    p (fun _ => z) = z.1 * p.curryLeft (1, 0) (fun _ => z) +
      z.2 * p.curryLeft (0, 1) (fun _ => z) := by
  have h : z = z.1 • ((1, 0) : Plane) + z.2 • ((0, 1) : Plane) := by
    ext <;> simp
  have hp : p (fun _ => z) = p.curryLeft z (fun _ => z) := by
    exact congrArg p (Fin.cons_self_tail (fun _ => z)).symm
  have he : p.curryLeft z = z.1 • p.curryLeft (1, 0) + z.2 • p.curryLeft (0, 1) := by
    simpa only [map_add, map_smul] using congrArg p.curryLeft h
  rw [hp, he]
  simp only [ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul]

private lemma cut_eval (n : ℕ) (p : Term (n + 1)) (z : Plane) :
    z.2 * cut n p (fun _ => z) =
      p (fun _ => z) - p (fun _ => (z.1, 0)) := by
  rw [split_first p z, split_first p (z.1, 0)]
  simp only [zero_mul, add_zero]
  cases n with
  | zero =>
    have he : (fun _ : Fin 0 => z) = fun _ => (z.1, 0) := Subsingleton.elim _ _
    rw [cut, he]
    ring
  | succ n =>
    rw [cut, ContinuousMultilinearMap.add_apply, ContinuousLinearMap.uncurryLeft_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    change z.2 * (_ + z.1 * cut n (p.curryLeft (1, 0)) (fun _ => z)) = _
    linear_combination z.1 * cut_eval n (p.curryLeft (1, 0)) z

private lemma cut_bound (n : ℕ) (p : Term (n + 1)) : ‖cut n p‖ ≤ 2 ^ n * ‖p‖ := by
  have h : ‖p.curryLeft (0, 1)‖ ≤ ‖p‖ := by
    simpa [Prod.norm_def] using p.curryLeft.le_opNorm (0, 1)
  cases n with
  | zero => simpa [cut]
  | succ n =>
    have hx : ‖p.curryLeft (1, 0)‖ ≤ ‖p‖ := by
      simpa [Prod.norm_def] using p.curryLeft.le_opNorm (1, 0)
    have hf : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      simpa using norm_fst_le z
    rw [cut]
    apply (norm_add_le _ _).trans
    rw [ContinuousLinearMap.uncurryLeft_norm, ContinuousLinearMap.norm_smulRight_apply]
    have h₁ := cut_bound n (p.curryLeft (1, 0))
    calc
      _ ≤ ‖p‖ + 1 * (2 ^ n * ‖p‖) := by gcongr; exact h₁.trans (by gcongr)
      _ ≤ _ := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
          (norm_nonneg p)]

private def quotientSeries (p : Series) : Series := fun n => cut n (p (n + 1))

private lemma quotient_radius (p : Series) (hp : 0 < p.radius) :
    0 < (quotientSeries p).radius := by
  obtain ⟨C, r, hC, hr, hb⟩ := p.le_mul_pow_of_radius_pos hp
  let ρ : ℝ≥0 := ⟨(2 * r)⁻¹, by positivity⟩
  have hρ : 0 < ρ := by change 0 < (2 * r)⁻¹; positivity
  refine (ENNReal.coe_pos.mpr hρ).trans_le ((quotientSeries p).le_radius_of_bound (C * r) ?_)
  intro n
  calc
    _ ≤ (2 ^ n * (C * r ^ (n+1))) * (↑ρ : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right ((cut_bound n _).trans
        (mul_le_mul_of_nonneg_left (hb _) (by positivity))) (by positivity)
    _ = _ := by
      change _ * ((2 * r)⁻¹) ^ n = _
      rw [inv_pow, mul_pow, pow_succ]
      field_simp

private lemma local_factor {f : Fn} (x : ℝ) (hf : AnalyticAt ℝ f (x, 0)) :
    ∃ g : Fn, AnalyticAt ℝ g (x, 0) ∧
      ∀ᶠ z in 𝓝 ((x, 0) : Plane), z.2 * g z = f z - f (z.1, 0) := by
  obtain ⟨p, hp⟩ := hf
  let q := quotientSeries p
  have hq := q.hasFPowerSeriesOnBall (quotient_radius p hp.radius_pos)
  have hsub : AnalyticAt ℝ (fun z : Plane => z - (x, 0)) (x, 0) :=
    analyticAt_id.fun_sub analyticAt_const
  refine ⟨fun z => q.sum (z - (x, 0)), AnalyticAt.comp (g := q.sum) (by simpa using hq.analyticAt) hsub, ?_⟩
  have ht : Tendsto (fun z : Plane => (z.1, (0 : ℝ))) (𝓝 (x, 0)) (𝓝 (x, 0)) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  have hs : Tendsto (fun z : Plane => z - (x, 0)) (𝓝 (x, 0)) (𝓝 0) := by
    simpa using hsub.continuousAt.tendsto
  filter_upwards [hp.eventually_hasSum_sub, ht.eventually hp.eventually_hasSum_sub,
    hs.eventually hq.eventually_hasSum_sub] with z hz hz' hqz
  have hdiff := (hasSum_nat_add_iff' 1).mpr (hz.sub hz')
  have he : (fun _ : Fin 0 => z - (x, (0 : ℝ))) =
      (fun _ => (z.1, (0 : ℝ)) - (x, 0)) := Subsingleton.elim _ _
  simp only [Finset.range_one, Finset.sum_singleton, he, sub_self, sub_zero] at hdiff
  have h := hqz.mul_left z.2
  simp only [sub_zero] at h
  refine h.unique ?_
  convert hdiff using 1
  funext n
  have hv : z - (x, 0) = (z.1 - x, z.2) := by
    obtain ⟨a,b⟩ := z
    simp
  simpa only [q, quotientSeries, hv, Prod.mk_sub_mk, sub_self] using
    cut_eval n (p (n + 1)) (z.1 - x, z.2)

end Division

/-- Divide the difference from the value on the horizontal axis by y.
The value on that axis is the vertical derivative. -/
def divY (f : Fn) (z : Plane) : ℝ := dslope (fun y => f (z.1, y)) 0 z.2

lemma mul_divY (f : Fn) (z : Plane) : z.2 * divY f z = f z - f (z.1, 0) := by
  simpa [divY, smul_eq_mul] using sub_smul_dslope (fun y => f (z.1, y)) 0 z.2

lemma analytic_divY {f : Fn} (hf : Analytic f) : Analytic (divY f) := by
  rintro ⟨x,y⟩
  by_cases hy : y = 0
  · subst y
    obtain ⟨g, hg, he⟩ := Division.local_factor x (hf _)
    apply hg.congr
    filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr he] with z hz hlocal
    by_cases hz0 : z.2 = 0
    · obtain ⟨w,t⟩ := z
      change t = 0 at hz0
      subst t
      have hm : AnalyticAt ℝ (fun t : ℝ => (w, t)) 0 := analyticAt_const.prod analyticAt_id
      have hg' := (hz.comp hm).continuousAt.tendsto
      have hf' := ((hf _).comp hm).differentiableAt
      have hd := (continuousAt_dslope_same.mpr hf').tendsto
      refine tendsto_nhds_unique_of_eventuallyEq
        (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ) hg')
        (tendsto_nhdsWithin_of_tendsto_nhds hd) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hm.continuousAt.eventually hlocal),
        self_mem_nhdsWithin] with t ht ht0
      exact mul_left_cancel₀ (show t ≠ 0 from ht0) (ht.trans (mul_divY f (w, t)).symm)
    · exact mul_left_cancel₀ hz0 (hlocal.self_of_nhds.trans (mul_divY f z).symm)
  · have h : AnalyticAt ℝ (fun z : Plane => (z.1, (0:ℝ))) (x,y) :=
      analyticAt_fst.prod analyticAt_const
    apply (((hf _).fun_sub ((hf _).comp h)).fun_div analyticAt_snd hy).congr
    filter_upwards [continuous_snd.continuousAt.eventually_ne hy] with z hz
    exact (div_eq_iff hz).mpr (by rw [mul_comm, mul_divY]; rfl)

/-- The same division in coordinates (x,s) with s = x + y. -/
def divS (f : Fn) (z : Plane) : ℝ :=
  divY (fun w => f (w.1, w.2 - w.1)) (z.1, z.1 + z.2)

lemma mul_divS (f : Fn) (z : Plane) : (z.1 + z.2) * divS f z = f z - f (z.1, -z.1) := by
  simpa [divS] using mul_divY (fun w => f (w.1, w.2 - w.1)) (z.1, z.1 + z.2)

lemma analytic_divS {f : Fn} (hf : Analytic f) : Analytic (divS f) := by
  have h : Analytic (fun w : Plane => f (w.1, w.2 - w.1)) :=
    fun _ => (hf _).comp (analyticAt_fst.prod (analyticAt_snd.fun_sub analyticAt_fst))
  exact fun _ => (analytic_divY h _).comp (analyticAt_fst.prod (analyticAt_fst.fun_add analyticAt_snd))

end BarNatan
