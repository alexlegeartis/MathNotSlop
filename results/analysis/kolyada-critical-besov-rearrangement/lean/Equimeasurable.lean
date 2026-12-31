import NormAudit
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

theorem dist_le_one (g : ℝ → ℝ) (y : ℝ) : dist g y ≤ 1 := by
  calc
    _ ≤ volume (Icc (0:ℝ) 1) := measure_mono inter_subset_left
    _ = 1 := by simp [Real.volume_Icc]

/-- Every strict sublevel of the distribution remains below some nearby upper level. -/
theorem dist_above_exists {g : ℝ → ℝ} {y : ℝ} {z : ℝ≥0∞} (hz : z < dist g y) :
    ∃ t : ℝ, y<t ∧ z < dist g t := by
  let A (n : ℕ) := Icc (0:ℝ) 1 ∩ {x : ℝ | y+dy n < |g x|}
  have hA : Monotone A := by
    intro i j hij x hx
    refine ⟨hx.1,?_⟩
    have h := dy_mono hij
    change y+dy j < |g x|
    have hx' : y+dy i < |g x| := hx.2
    linarith
  have heq : (⋃ n, A n) = Icc (0:ℝ) 1 ∩ {x : ℝ | y < |g x|} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,A]
    constructor
    · rintro ⟨n,hx,ht⟩
      exact ⟨hx,by linarith [dy_pos n]⟩
    · rintro ⟨hx,ht⟩
      have hlim : Tendsto dy atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show 0 < |g x|-y by linarith))).exists
      exact ⟨n,hx,by linarith⟩
  have hdist : dist g y = ⨆ n, dist g (y+dy n) := by
    unfold dist
    rw [← heq,hA.measure_iUnion]
  rw [hdist,lt_iSup_iff] at hz
  obtain ⟨n,hn⟩ := hz
  exact ⟨y+dy n,by linarith [dy_pos n],hn⟩

theorem rearr_gt_of_dist_gt {y s : ℝ} (hs : 0<s) (h : ENNReal.ofReal s < dist f y) :
    y < rearr f s := by
  obtain ⟨t,ht,hd⟩ := dist_above_exists h
  rw [rearr_def hs]
  refine ht.trans_le (le_csInf (levels_nonempty hs) ?_)
  intro w hw
  by_contra! hwt
  have hh := dist_antitone f hwt.le
  exact (not_lt_of_ge (hd.le.trans hh)) hw.2

theorem rearr_le_of_dist_lt {y s : ℝ} (hs : 0<s) (hy : 0<y) (h : dist f y < ENNReal.ofReal s) :
    rearr f s ≤ y := by
  rw [rearr_def hs]
  exact csInf_le (levels_bdd s) ⟨hy,h⟩

/-- Source Eq. (2.1): genuine equality of distributions (incl. flat regions). -/
theorem equimeasurable_rearr {y : ℝ} (hy : 0<y) : dist (rearr f) y = dist f y := by
  let m := (dist f y).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m ≤ 1 := by
    have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) (dist_le_one f y)
    simpa using h
  have hne : dist f y ≠ ∞ := ((dist_le_one f y).trans_lt (by simp)).ne
  have hm : ENNReal.ofReal m = dist f y := ENNReal.ofReal_toReal hne
  let B := Icc (0:ℝ) 1 ∩ {s : ℝ | y < |rearr f s|}
  have hsub : Ioo (0:ℝ) m ⊆ B := by
    intro s hs
    have hss : ENNReal.ofReal s < dist f y := by
      rw [← hm]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hs.1,hs.2])).2 hs.2
    exact ⟨⟨hs.1.le,hs.2.le.trans hm1⟩,by
      change y < |rearr f s|
      rw [abs_of_nonneg (rearr_bounds s).1]
      exact rearr_gt_of_dist_gt hs.1 hss⟩
  have hsup : B ⊆ Icc (0:ℝ) m := by
    intro s hs
    refine ⟨hs.1.1,?_⟩
    by_contra! h
    have ht : 0<s := hm0.trans_lt h
    have hss : dist f y < ENNReal.ofReal s := by
      rw [← hm]
      exact (ENNReal.ofReal_lt_ofReal_iff ht).2 h
    have H := rearr_le_of_dist_lt ht hy hss
    have hs' : y < |rearr f s| := hs.2
    rw [abs_of_nonneg (rearr_bounds s).1] at hs'
    linarith
  apply le_antisymm
  · calc
      _ ≤ volume (Icc (0:ℝ) m) := measure_mono hsup
      _ = _ := by rw [Real.volume_Icc,sub_zero,hm]
  · calc
      _ = volume (Ioo (0:ℝ) m) := by rw [Real.volume_Ioo,sub_zero,hm]
      _ ≤ _ := measure_mono hsub
end
end Kolyada
