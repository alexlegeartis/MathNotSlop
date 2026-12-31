import Duration

namespace MS
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

/-- The actual Stieltjes measure has the right-continuous value as its CDF. -/
theorem μ_Iic (P : Param) (x : ℝ) : μ P (Iic x)=ENNReal.ofReal (cdf P x) := by
  unfold μ
  rw [StieltjesFunction.measure_Iic (cdf P) (cdf_bot P),sub_zero]

theorem cdf_ae_eq (P : Param) : (fun x => cdf P x) =ᵐ[(volume : Measure ℝ)] w P := by
  filter_upwards [(w_profile P).mono.countable_not_continuousAt.ae_notMem volume] with x hx
  have hh : ContinuousAt (w P) x := by simpa only [mem_ofPred_eq,not_not] using hx
  rw [cdf_eq]
  exact hh.continuousWithinAt.rightLim_eq

/-- The original, possibly not right-continuous value is a.e. the CDF of
the measure just proved countably carried. -/
theorem value_ae_cdf (P : Param) :
    w P =ᵐ[(volume : Measure ℝ)] (fun x => (μ P (Iic x)).toReal) := by
  filter_upwards [cdf_ae_eq P] with x hx
  rw [μ_Iic,ENNReal.toReal_ofReal (cdf_bounds P x).1]
  exact hx.symm

/-- Strict increase implies every open subinterval of the active region
has positive Stieltjes mass. -/
theorem μ_interval_pos (P : Param) {u v : ℝ} (hu : 0≤u) (hv : v≤P.R) (huv : u<v) :
    0<μ P (Ioo u v) := by
  let a := (3*u+v)/4
  let b := (u+v)/2
  let c := (u+3*v)/4
  have hua : u<a := by dsimp [a]; linarith
  have hab : a<b := by dsimp [a,b]; linarith
  have hbc : b<c := by dsimp [b,c]; linarith
  have hcv : c<v := by dsimp [c]; linarith
  have hac : a<c := hab.trans hbc
  have hai : a∈Ioo 0 P.R := ⟨hu.trans_lt hua,(hac.trans (hcv.trans_le hv))⟩
  have hbi : b∈Ioo 0 P.R := ⟨hai.1.trans hab,hbc.trans (hcv.trans_le hv)⟩
  have hci : c∈Ioo 0 P.R := ⟨hbi.1.trans hbc,hcv.trans_le hv⟩
  have h1 : cdf P a≤w P b := (w_profile P).mono.rightLim_le hab
  have h2 : w P c≤cdf P c := (w_profile P).mono.le_rightLim le_rfl
  have hw := strict_increase P hbi hci hbc
  have hpos : 0<μ P (Ioc a c) := by
    unfold μ
    rw [StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  refine hpos.trans_le (measure_mono ?_)
  intro x hx
  exact ⟨hua.trans hx.1,hx.2.trans_lt hcv⟩

/-- Every interior open interval contains a positive atom from the explicit
countable displacement carrier. -/
theorem dense_atoms (P : Param) {u v : ℝ} (hu : 0≤u) (hv : v≤P.R) (huv : u<v) :
    ∃ x∈Ioo u v, x∈carrier P ∧ 0<μ P {x} := by
  let E := Ioo u v ∩ carrier P
  have hc : E.Countable := (carrier_countable P).mono inter_subset_right
  have hpos := μ_interval_pos P hu hv huv
  have hnull : μ P (Ioo u v \ E)=0 := by
    apply measure_mono_null (μ := μ P) _ (μ_countably_carried P)
    intro x hx hx'
    exact hx.2 ⟨hx.1,hx'⟩
  have hposE : 0<μ P E := by
    have hset : Ioo u v \ (Ioo u v \ E)=E := by
      ext x
      simp only [Set.mem_sdiff,mem_inter_iff,E]
      tauto
    rw [← measure_sdiff_null (s:=Ioo u v) hnull,hset] at hpos
    exact hpos
  haveI : Countable ↥E := hc.to_subtype
  have heq : E = ⋃ x : ↥E, ({x.val} : Set ℝ) := by
    ext x; simp
  rw [heq] at hposE
  obtain ⟨x,hx⟩ := exists_measure_pos_of_not_measure_iUnion_null (ne_of_gt hposE)
  exact ⟨x.val,x.property.1,x.property.2,hx⟩

/-- Positive atom implies a genuine discontinuity of the value function. -/
theorem atom_discontinuity (P : Param) {x : ℝ} (h : 0<μ P {x}) :
    ¬ ContinuousAt (w P) x := by
  intro hc
  have hr : cdf P x=w P x := hc.continuousWithinAt.rightLim_eq
  have hL : Function.leftLim (cdf P) x=w P x := by
    rw [(cdf_mono P).leftLim_eq_sSup]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨cdf P (x-1),⟨x-1,show x-1<x by linarith,rfl⟩⟩
      · rintro z ⟨y,hy,rfl⟩
        exact (w_profile P).mono.rightLim_le hy
    · have hcont : Tendsto (w P) (𝓝[<] x) (𝓝 (w P x)) := hc.continuousWithinAt
      apply le_of_tendsto hcont
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hb : BddAbove (cdf P '' Iio x) := ⟨1,by rintro _ ⟨z,hz,rfl⟩; exact (cdf_bounds P z).2⟩
      exact ((w_profile P).mono.le_rightLim le_rfl).trans (le_csSup hb ⟨y,hy,rfl⟩)
  unfold μ at h
  rw [StieltjesFunction.measure_singleton,hr,hL,sub_self,ENNReal.ofReal_zero] at h
  exact lt_irrefl _ h

theorem dense_discontinuities (P : Param) {u v : ℝ} (hu : 0≤u) (hv : v≤P.R) (huv : u<v) :
    ∃ x∈Ioo u v, ¬ ContinuousAt (w P) x := by
  obtain ⟨x,hx,_,hatom⟩ := dense_atoms P hu hv huv
  exact ⟨x,hx,atom_discontinuity P hatom⟩

end
end MS
