import Mixed
import SupportGeometry
open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set Topology
namespace MS
noncomputable section

variable {n : ℕ} (μ : Measure (U n)) [IsFiniteMeasure μ]
-- A continuous nonnegative integrand that is positive at a supported point
-- has strictly positive integral. Adapted from the V-2150 support suggestion.
lemma pos_integral_support {f : U n→ℝ} (hf : Continuous f) (hn : ∀ u,0≤f u) (hi : Integrable f μ)
    {u : U n} (hu : u∈μ.support) (hp : 0<f u) : 0<∫ x,f x ∂μ := by
  have hs : Function.support f ∈ 𝓝 u := (isOpen_ne_fun hf continuous_const).mem_nhds hp.ne'
  exact (integral_pos_iff_support_of_nonneg hn hi).mpr ((Measure.mem_support_iff_forall u).mp hu _ hs)

lemma aPower_integrable (cub : CubatureInput) (hi : IsoMeasure μ) {j : ℕ} (hj : 0<j) :
    Integrable (fun x : U n=>aPower μ j (x:E n)) μ := by
  apply Integrable.of_bound (C:=1)
  · exact ((aPower_continuous cub μ j).comp continuous_subtype_val).aestronglyMeasurable
  · apply ae_of_all; intro x
    rw [Real.norm_of_nonneg (aPower_nonneg μ j _)]
    exact aPower_le_one μ hi hj x

theorem fourth_lt_of_not_cross (cub : CubatureInput) (hi : IsoMeasure μ) (hc : ¬IsCross μ) : fourth μ<(n:ℝ) := by
  have hbad : ¬NoBadPair μ := fun h=>hc (no_bad_cross μ hi h)
  unfold NoBadPair at hbad
  push_neg at hbad
  obtain ⟨u,hu,v,hv,h0,h1⟩ := hbad
  have hpos : 0 < |inner ℝ (u:E n) (v:E n)| := lt_of_le_of_ne (abs_nonneg _) h0.symm
  have hlt : |inner ℝ (u:E n) (v:E n)|<1 := lt_of_le_of_ne (unit_inner_abs u v) h1
  let g : U n→ℝ := fun y=>(inner ℝ (u:E n) (y:E n))^2-(inner ℝ (u:E n) (y:E n))^4
  have hg (y : U n) : 0≤g y := by
    have hb : (inner ℝ (u:E n) (y:E n))^2≤1 := by
      nlinarith [sq_abs (inner ℝ (u:E n) (y:E n)),unit_inner_abs u y,abs_nonneg (inner ℝ (u:E n) (y:E n))]
    unfold g; nlinarith [mul_nonneg (sq_nonneg (inner ℝ (u:E n) (y:E n))) (sub_nonneg.mpr hb)]
  have hgv : 0<g v := by
    have hb : (inner ℝ (u:E n) (v:E n))^2<1 := by nlinarith [sq_abs (inner ℝ (u:E n) (v:E n))]
    have hp : 0<(inner ℝ (u:E n) (v:E n))^2 := by nlinarith [sq_abs (inner ℝ (u:E n) (v:E n)),sq_pos_of_pos hpos]
    unfold g; nlinarith [mul_pos hp (sub_pos.mpr hb)]
  have hgc : Continuous g := ((continuous_const.inner continuous_subtype_val).pow 2).sub ((continuous_const.inner continuous_subtype_val).pow 4)
  have hi2 := pow_inner_integrable μ (u:E n) 2
  have hi4 := pow_inner_integrable μ (u:E n) 4
  have hgi := pos_integral_support μ hgc hg (hi2.sub hi4) hv hgv
  unfold g at hgi
  rw [integral_sub hi2 hi4,hi (u:E n),unit_norm,one_pow] at hgi
  have hau : aPower μ 2 (u:E n)<1 := by unfold aPower; exact sub_pos.mp hgi
  let h : U n→ℝ := fun x=>1-aPower μ 2 (x:E n)
  have hhc : Continuous h := continuous_const.sub ((aPower_continuous cub μ 2).comp continuous_subtype_val)
  have hh (x : U n) : 0≤h x := sub_nonneg.mpr (aPower_le_one μ hi (by norm_num) x)
  have hhu : 0<h u := sub_pos.mpr hau
  have hii := aPower_integrable μ cub hi (show 0<(2:ℕ) by norm_num)
  have hp := pos_integral_support μ hhc hh ((integrable_const 1).sub hii) hu hhu
  unfold h at hp
  rw [integral_sub (integrable_const 1) hii,integral_const] at hp
  obtain ⟨C⟩ := cub n μ 2
  simp only [smul_eq_mul,mul_one,C.mass le_rfl hi] at hp
  exact sub_pos.mp hp

end
end MS
