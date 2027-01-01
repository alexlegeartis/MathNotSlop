import Statements
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Maxima

theorem expo_analytic (p a x : ℝ) : AnalyticAt ℝ (expo p a) x := by
  unfold expo
  exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))

theorem analytic_sign {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    ∃ B, 0<B ∧ OneSign f g B := by
  let h := fun x=>f x-g x
  have ha : AnalyticAt ℝ h 0 := hf.sub hg
  by_cases hz : ∀ᶠ x in 𝓝 (0:ℝ), h x=0
  · obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hz
    refine ⟨δ/2,by positivity,Or.inl ?_⟩
    intro x hx
    have hball : x∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
      linarith [hx.2]
    have he := hh hball
    exact (sub_eq_zero.mp he).symm.le
  · obtain ⟨j,u,hu,hu0,heq⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    rcases hu0.lt_or_gt with hn|hp
    · have hnegative : ∀ᶠ x in 𝓝 (0:ℝ), u x<0 :=
        hu.continuousAt.eventually (Iio_mem_nhds hn)
      obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (heq.and hnegative)
      refine ⟨δ/2,by positivity,Or.inr ?_⟩
      intro x hx
      have hball : x∈Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
        linarith [hx.2]
      have hp := hh hball
      have hz : h x≤0 := by
        rw [hp.1,sub_zero,smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx.1 _) hp.2.le
      exact sub_nonpos.mp hz
    · have hpositive : ∀ᶠ x in 𝓝 (0:ℝ), 0<u x :=
        hu.continuousAt.eventually (Ioi_mem_nhds hp)
      obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (heq.and hpositive)
      refine ⟨δ/2,by positivity,Or.inl ?_⟩
      intro x hx
      have hball : x∈Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
        linarith [hx.2]
      have hp := hh hball
      have hz : 0≤h x := by
        rw [hp.1,sub_zero,smul_eq_mul]
        exact mul_nonneg (pow_nonneg hx.1 _) hp.2.le
      exact sub_nonneg.mp hz

theorem analytic_admissible {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    ∃ A B, 0<A ∧ 0<B ∧ ContDiffOn ℝ (Cut n) f (Icc 0 A) ∧
        OneSign f (expo (f 0) (slope f A)) B := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), AnalyticAt ℝ f x := hf.eventually_analyticAt
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp he
  let A := δ/2
  have hA : 0<A := by dsimp [A]; positivity
  have hdiff : ContDiffOn ℝ (Cut n) f (Icc 0 A) := by
    intro x hx
    have hb : x∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
      have hu := hx.2; dsimp [A] at hu; linarith
    exact (hh hb).contDiffAt.contDiffWithinAt
  obtain ⟨B,hB,hord⟩ := analytic_sign hf (expo_analytic (f 0) (slope f A) 0)
  exact ⟨A,B,hA,hB,hdiff,hord⟩

theorem analytic_characterization (titch : TitchmarshPrior) {m n : ℕ}
    (hm : 1≤m) (hmn : m<n) {f : ℝ→ℝ} (pdf : Pdf f) (hp : 0<f 0)
    (hf : AnalyticAt ℝ f 0) (ident : DistributionIdentity f m (n-m)) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] (fun x=>f 0*Real.exp (-(f 0)*x)) := by
  obtain ⟨A,B,hA,hB,hdf,hord⟩ := analytic_admissible hf n
  exact yanev_chakraborty titch hm hmn pdf hp hA hB hdf hord ident

end Maxima
