import Stereo

namespace RH
open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

/-- Two-sided Lipschitz maps preserve actual Hausdorff dimension, proved
    directly via mathlib's Hausdorff measure image estimates. -/
theorem dim_image_bilip {A B:Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    {S:Set A} {d:ℝ} (hd:HasDim S d) (hd0:0≤d) {f:A→B} {g:B→A} {K L:ℝ≥0}
    (hf:LipschitzOnWith K f S) (hg:LipschitzOnWith L g (f '' S))
    (hgf:∀ x∈S,g (f x)=x) : HasDim (f '' S) d:=by
  have E:g '' (f '' S)=S:=by
    ext x
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      rw [hgf z hz]; exact hz
    · intro hx
      exact ⟨f x,⟨x,hx,rfl⟩,hgf x hx⟩
  constructor
  · intro s hs hsd
    have H:=hg.hausdorffMeasure_image_le hs.le
    rw [E,hd.1 s hs hsd] at H
    by_contra hh
    have hfin:((L:ℝ≥0∞)^s)*(Measure.hausdorffMeasure s) (f '' S)<⊤:=
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.coe_ne_top)
        (lt_top_iff_ne_top.mpr hh)
    exact (not_lt_of_ge H) hfin
  · intro s hsd
    have hs0:0≤s:=hd0.trans hsd.le
    have H:=hf.hausdorffMeasure_image_le hs0
    rw [hd.2 s hsd,mul_zero] at H
    exact nonpos_iff_eq_zero.mp H

/-- Finite addition does not change a positive Hausdorff dimension. -/
lemma dim_insert {A:Type*} [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    {S:Set A} {d:ℝ} (hd:HasDim S d) (hd0:0≤d) (x:A) : HasDim (insert x S) d:=by
  constructor
  · intro s hs hsd
    have H:=measure_mono (μ:=Measure.hausdorffMeasure s) (subset_insert x S)
    rw [hd.1 s hs hsd] at H
    exact top_le_iff.mp H
  · intro s hsd
    have hs0:0<s:=hd0.trans_lt hsd
    letI := Measure.nullSingletonClass_hausdorff A hs0
    rw [←singleton_union]
    apply nonpos_iff_eq_zero.mp
    apply (measure_union_le _ _).trans
    rw [measure_singleton,hd.2 s hsd,zero_add]

lemma finiteIdeal_in_box {m:ℕ} (D:Family m) : finiteIdeal (Fset D)⊆unitBoxX m:=by
  intro x hx i
  rcases hx with ⟨f,hf,rfl⟩|⟨j,rfl⟩
  · exact ⟨by simpa [base,abs_of_nonneg (F_coord D hf i).1] using (F_coord D hf i).2,by simp [base]⟩
  · refine ⟨by simp [normal],?_⟩
    change |e j i|≤1
    unfold e
    split <;> norm_num

noncomputable def stereoLip (m:ℕ) : ℝ≥0 := ⟨4*((m:ℝ)+1),by positivity⟩
noncomputable def unstereoLip (m:ℕ) : ℝ≥0 := ⟨(2*(m:ℝ)+1)^2,by positivity⟩
lemma stereo_lipschitzOn {m:ℕ} (S:Set (X m)) (hS:S⊆unitBoxX m) :
    LipschitzOnWith (stereoLip m) stereo S:=by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact stereo_lipschitz_bound (hS hx) (hS hy)
lemma unstereo_lipschitzOn {m:ℕ} (S:Set (X m)) (hS:S⊆unitBoxX m) :
    LipschitzOnWith (unstereoLip m) unstereo (stereo '' S):=by
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [unstereo_stereo,unstereo_stereo]
  exact stereo_inverse_bound (hS hx) (hS hy)

noncomputable def idealSet {m:ℕ} (D:Family m) : Set (H m) :=
  insert (north m) (stereo '' finiteIdeal (Fset D))

theorem idealSet_compact {m:ℕ} (D:Family m) : IsCompact (idealSet D):=
  ((finiteIdeal_compact D).image continuous_stereo).insert _
theorem idealSet_sphere {m:ℕ} (D:Family m) : idealSet D⊆idealSphere m:=by
  intro p hp
  rcases hp with rfl|⟨x,hx,rfl⟩
  · exact north_sphere m
  · exact stereo_sphere x
theorem idealSet_dimension {m:ℕ} (D:Family m) (hm:0<m) :
    HasDim (idealSet D) (m:ℝ):=by
  have H:=dim_image_bilip (finiteIdeal_dimension D hm) (by positivity : 0≤(m:ℝ))
    (stereo_lipschitzOn _ (finiteIdeal_in_box D))
    (unstereo_lipschitzOn _ (finiteIdeal_in_box D)) (fun x _=>unstereo_stereo x)
  exact dim_insert H (by positivity) (north m)
theorem finite_endpoints_sphere {m:ℕ} (D:Family m) :
    insert (north m) (stereo '' finiteLimit (Fset D))=idealSet D:=by rw [finiteLimit_eq];rfl

end RH
