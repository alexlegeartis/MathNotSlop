import ExampleRange
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart.Example
noncomputable section
local instance : MeasurableSpace (Lp ℝ ∞ μ) := borel _
local instance : BorelSpace (Lp ℝ ∞ μ) := ⟨rfl⟩

/-- Ordinary Vitali theorem, transferred affinely into this open interval. -/
def VitaliInterval : Prop :=
  ∃ A : Set ℝ, A ⊆ Ioo 0 (1/2) ∧ ¬ NullMeasurableSet A volume

theorem separation_dist {r s : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hne : r ≠ s) :
    2/5 < dist (Z r) (Z s) := by
  rw [dist_eq_norm]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [norm_sub_rev]
    exact Z_separation hr.1 hlt hs.2
  · exact Z_separation hs.1 hgt hr.2

theorem not_norm_nullMeasurable (hv : VitaliInterval) :
    ¬ NullMeasurable Z (volume.restrict (Ioo (-1) 1)) := by
  intro hmeas
  obtain ⟨A,hA,hAn⟩ := hv
  let U : Set (Lp ℝ ∞ μ) := ⋃ r ∈ A, Metric.ball (Z r) (1/5)
  have hopen : IsOpen U := isOpen_iUnion (fun r => isOpen_iUnion (fun _ => Metric.isOpen_ball))
  have heq : Z ⁻¹' U ∩ Ioo (0:ℝ) (1/2) = A := by
    ext x
    constructor
    · rintro ⟨hx,hxi⟩
      rcases mem_iUnion.1 hx with ⟨r,hr⟩
      rcases mem_iUnion.1 hr with ⟨hrA,hrball⟩
      by_cases h : x = r
      · simpa [h] using hrA
      · have hd := separation_dist hxi (hA hrA) h
        have hlt : dist (Z x) (Z r) < 1/5 := hrball
        linarith
    · intro hx
      refine ⟨mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨hx,?_⟩⟩,hA hx⟩
      exact Metric.mem_ball_self (by norm_num)
  have hpre : NullMeasurableSet (Z ⁻¹' U) (volume.restrict (Ioo (-1) 1)) :=
    hmeas hopen.measurableSet
  have hpre' := (nullMeasurableSet_restrict measurableSet_Ioo.nullMeasurableSet).1 hpre
  have hsmall : (Z ⁻¹' U ∩ Ioo (-1) 1) ∩ Ioo (0:ℝ) (1/2) =
      Z ⁻¹' U ∩ Ioo (0:ℝ) (1/2) := by
    ext x; constructor
    · rintro ⟨⟨hx,_⟩,hxi⟩; exact ⟨hx,hxi⟩
    · rintro ⟨hx,hxi⟩
      exact ⟨⟨hx,⟨by linarith [hxi.1],by linarith [hxi.2]⟩⟩,hxi⟩
  have h := hpre'.inter (show NullMeasurableSet (Ioo (0:ℝ) (1/2)) volume from measurableSet_Ioo.nullMeasurableSet)
  rw [hsmall,heq] at h
  exact hAn h

theorem not_bochner (hv : VitaliInterval) :
    ¬ AEStronglyMeasurable Z (volume.restrict (Ioo (-1) 1)) :=
  fun h => not_norm_nullMeasurable hv h.aemeasurable.nullMeasurable

/-- The normalization discontinuity occurs in a concrete sequence of levels. -/
def seq (n : ℕ) : ℝ := ((n:ℝ)+3)⁻¹
theorem seq_pos (n : ℕ) : 0 < seq n := by unfold seq; positivity
theorem seq_small (n : ℕ) : seq n < 1/2 := by
  unfold seq
  rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
  have hn : 0 ≤ (n:ℝ) := by positivity
  linarith
theorem seq_lim : Tendsto seq atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp h

theorem half_limit (P : Pairing) (f : E) :
    Tendsto (fun n => DZ P (seq n) f) atTop (𝓝 (DZ P 0 f / 2)) := by
  have hc := (A_cont P f).continuousAt.tendsto.comp seq_lim
  have hnorm : Tendsto (fun n => ‖H (seq n)‖) atTop (𝓝 2) := by
    have hh : (fun n => ‖H (seq n)‖) = fun n => 2+seq n := by
      funext n
      exact H_norm_pos (seq_pos n) (seq_small n)
    rw [hh]
    simpa using tendsto_const_nhds.add seq_lim
  have heq : (fun n => DZ P (seq n) f) = fun n => A P (seq n) f/‖H (seq n)‖ := by
    funext n; exact DZ_eq P (seq n) f
  rw [heq, DZ_eq P 0 f, H_norm_zero, div_one]
  exact hc.div hnorm (by norm_num)

theorem literal_G5_fails (P : Pairing) (hspan : (exFamily P).LevelSpan)
    (hdense : Dense (Submodule.span ℝ B : Set E))
    (hquot : UnitKernelDistance E) :
    ¬ (exFamily P).G5Sequence 0 seq := by
  let D := exFamily P
  have hl : ∀ r ∈ D.J, D.G left < r := by
    intro r hr
    change Gamma P left < r
    rw [left_level]
    exact hr.1
  have h0 : (0:ℝ) ∈ D.J := ⟨by norm_num,by norm_num⟩
  have hseq (n : ℕ) : seq n ∈ D.J := ⟨by linarith [seq_pos n],by linarith [seq_small n]⟩
  have hdist (r : ℝ) (hr : r ∈ D.J) (x : E) :
      Metric.infDist x (Submodule.span ℝ (D.Level r) : Set E) = |DZ P r x| := by
    rw [← Metric.infDist_closure, D.close_span_level left left_mem hl hspan hdense r hr,
      hquot (D.Z r) (D.normOne r hr) x]
    rfl
  rintro ⟨x,hx,hx',hlim⟩
  have hxz : DZ P 0 x ≠ 0 := fun h => hx' ((hspan 0 h0 x).2 ⟨hx,h⟩)
  have hfun : (fun n => Metric.infDist x (Submodule.span ℝ (D.Level (seq n)) : Set E)) =
      fun n => |DZ P (seq n) x| := by funext n; exact hdist _ (hseq n) x
  change Tendsto (fun n => Metric.infDist x (Submodule.span ℝ (D.Level (seq n)) : Set E))
    atTop (𝓝 (Metric.infDist x (Submodule.span ℝ (D.Level 0) : Set E))) at hlim
  rw [hfun, hdist 0 h0 x] at hlim
  have hhalf := (half_limit P x).abs
  have he := tendsto_nhds_unique hlim hhalf
  rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at he
  linarith [abs_pos.mpr hxz]

end
end Steinwart.Example
