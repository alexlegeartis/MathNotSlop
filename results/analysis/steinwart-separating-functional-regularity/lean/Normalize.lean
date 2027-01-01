import Uniform
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter
open scoped Topology
namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Precisely Lemma 8.3 of Steinwart 2015, pp.21–22, used without
    separability or completeness. -/
def UnitKernelDistance (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (z : E →L[ℝ] ℝ), ‖z‖ = 1 → ∀ x : E,
    Metric.infDist x {y | z y = 0} = |z x|

namespace Family
variable (D : Family E) (m : E)
variable (hm : m ∈ D.B) (hlo : ∀ r ∈ D.J, D.G m < r)

def Level (r : ℝ) : Set E := {x | x ∈ D.B ∧ D.G x = r}

/-- Steinwart Lemma 6.9 on H, before closure in E. -/
def LevelSpan : Prop :=
  ∀ r ∈ D.J, ∀ x : E,
    x ∈ (Submodule.span ℝ (D.Level r) : Set E) ↔
      x ∈ (Submodule.span ℝ D.B : Set E) ∧ D.Z r x = 0

include hm hlo in
theorem norm_K (r : ℝ) (hr : r ∈ D.J) : ‖D.K m r‖ = (-D.Z r m)⁻¹ := by
  have hn := D.left_denom m hm hlo r hr
  rw [K, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), D.normOne r hr, mul_one]

include hm hlo in
theorem norm_K_pos (r : ℝ) (hr : r ∈ D.J) : 0 < ‖D.K m r‖ :=
  (D.norm_K m hm hlo r hr) ▸ inv_pos.mpr (D.left_denom m hm hlo r hr)

include hm hlo in
theorem normalize (r : ℝ) (hr : r ∈ D.J) (x : E) :
    D.Z r x = D.K m r x / ‖D.K m r‖ := by
  have hn := D.left_denom m hm hlo r hr
  rw [D.norm_K m hm hlo r hr]
  simp only [K, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hz : D.Z r m ≠ 0 := by linarith
  field_simp

include hm hlo in
theorem close_span_level (hspan : D.LevelSpan)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (r : ℝ) (hr : r ∈ D.J) :
    closure (Submodule.span ℝ (D.Level r) : Set E) = {x | D.Z r x = 0} := by
  let H : Set E := Submodule.span ℝ D.B
  let S : Set E := Submodule.span ℝ (D.Level r)
  have hc : IsClosed {x | D.Z r x = 0} := isClosed_eq (D.Z r).continuous continuous_const
  apply Set.Subset.antisymm
  · exact closure_minimal (fun x hx => ((hspan r hr x).1 hx).2) hc
  · intro x hx
    have hz : D.Z r m ≠ 0 := by linarith [D.left_denom m hm hlo r hr]
    let P : E → E := fun y => y - (D.Z r y / D.Z r m) • m
    have hp : Continuous P := continuous_id.sub (((D.Z r).continuous.div_const _).smul continuous_const)
    have hclosed : IsClosed (P ⁻¹' closure S) := isClosed_closure.preimage hp
    have hsub : H ⊆ P ⁻¹' closure S := by
      intro y hy
      apply subset_closure
      apply (hspan r hr (P y)).2
      constructor
      · exact Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (Submodule.subset_span hm))
      · change D.Z r (y - (D.Z r y / D.Z r m) • m) = 0
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp <;> ring
    have hall := closure_minimal hsub hclosed
    change Dense H at hdense
    rw [hdense.closure_eq] at hall
    have hpx : P x ∈ closure S := hall (Set.mem_univ x)
    change D.Z r x = 0 at hx
    simpa [P, hx] using hpx

include hm hlo in
theorem level_dist (hspan : D.LevelSpan)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hquot : UnitKernelDistance E) (r : ℝ) (hr : r ∈ D.J) (x : E) :
    Metric.infDist x (Submodule.span ℝ (D.Level r) : Set E) =
      |D.K m r x| / ‖D.K m r‖ := by
  rw [← Metric.infDist_closure, D.close_span_level m hm hlo hspan hdense r hr,
    hquot (D.Z r) (D.normOne r hr) x, D.normalize m hm hlo r hr x, abs_div,
    abs_of_pos (D.norm_K_pos m hm hlo r hr)]

def G5Sequence (r : ℝ) (u : ℕ → ℝ) : Prop :=
  ∃ x ∈ (Submodule.span ℝ D.B : Set E),
    x ∉ (Submodule.span ℝ (D.Level r) : Set E) ∧
    Tendsto (fun n => Metric.infDist x (Submodule.span ℝ (D.Level (u n)) : Set E))
      atTop (𝓝 (Metric.infDist x (Submodule.span ℝ (D.Level r) : Set E)))

include hm hlo in
theorem normalization_sequence (hspan : D.LevelSpan)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hquot : UnitKernelDistance E)
    (r : ℝ) (hr : r ∈ D.J) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ D.J)
    (hc : ∀ x : E, Tendsto (fun n => D.K m (u n) x) atTop (𝓝 (D.K m r x))) :
    (Tendsto (fun n => ‖D.K m (u n)‖) atTop (𝓝 ‖D.K m r‖)) ↔
      (∀ x : E, Tendsto (fun n => D.Z (u n) x) atTop (𝓝 (D.Z r x))) := by
  have hn := D.norm_K_pos m hm hlo r hr
  constructor
  · intro h x
    have heq : (fun n => D.Z (u n) x) = fun n => D.K m (u n) x / ‖D.K m (u n)‖ :=
      funext fun n => D.normalize m hm hlo (u n) (hu n) x
    rw [heq, D.normalize m hm hlo r hr x]
    exact (hc x).div h hn.ne'
  · intro h
    have heq : (fun n => ‖D.K m (u n)‖) = fun n => (-D.Z (u n) m)⁻¹ :=
      funext fun n => D.norm_K m hm hlo (u n) (hu n)
    rw [heq, D.norm_K m hm hlo r hr]
    exact (h m).neg.inv₀ (D.left_denom m hm hlo r hr).ne'

include hm hlo in
theorem G5_sequence_iff (hspan : D.LevelSpan)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hquot : UnitKernelDistance E)
    (r : ℝ) (hr : r ∈ D.J) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ D.J)
    (hc : ∀ x : E, Tendsto (fun n => D.K m (u n) x) atTop (𝓝 (D.K m r x))) :
    D.G5Sequence r u ↔ Tendsto (fun n => ‖D.K m (u n)‖) atTop (𝓝 ‖D.K m r‖) := by
  constructor
  · rintro ⟨x, hx, hx', hdist⟩
    have hxz : D.Z r x ≠ 0 := fun h => hx' ((hspan r hr x).2 ⟨hx,h⟩)
    have hdpos : 0 < Metric.infDist x (Submodule.span ℝ (D.Level r) : Set E) := by
      rw [← Metric.infDist_closure, D.close_span_level m hm hlo hspan hdense r hr, hquot _ (D.normOne r hr)]
      exact abs_pos.mpr hxz
    have hcalc := (hc x).abs.div hdist hdpos.ne'
    have htarget : |D.K m r x| / Metric.infDist x (Submodule.span ℝ (D.Level r) : Set E) =
        ‖D.K m r‖ := by
      rw [D.level_dist m hm hlo hspan hdense hquot r hr x]
      have hkn : D.K m r x ≠ 0 := by
        intro h
        rw [D.normalize m hm hlo r hr x, h, zero_div] at hxz
        contradiction
      field_simp
    rw [htarget] at hcalc
    apply hcalc.congr'
    have hevent : ∀ᶠ n in atTop, 0 < Metric.infDist x (Submodule.span ℝ (D.Level (u n)) : Set E) :=
      hdist.eventually (Ioi_mem_nhds hdpos)
    filter_upwards [hevent] with n hn
    change |D.K m (u n) x| / Metric.infDist x (Submodule.span ℝ (D.Level (u n)) : Set E) = ‖D.K m (u n)‖
    rw [D.level_dist m hm hlo hspan hdense hquot (u n) (hu n) x] at hn ⊢
    have hkn : D.K m (u n) x ≠ 0 := by intro h; simp [h] at hn
    have hn' := (D.norm_K_pos m hm hlo (u n) (hu n)).ne'
    field_simp
  · intro h
    refine ⟨m, Submodule.subset_span hm, ?_, ?_⟩
    · intro hm'
      exact (D.left_denom m hm hlo r hr).ne' (by simp [((hspan r hr m).1 hm').2])
    · have hcont := (hc m).abs.div h (D.norm_K_pos m hm hlo r hr).ne'
      rw [D.level_dist m hm hlo hspan hdense hquot r hr m]
      apply hcont.congr'
      exact Filter.Eventually.of_forall (fun n => (D.level_dist m hm hlo hspan hdense hquot (u n) (hu n) m).symm)

end Family
end
end Steinwart
