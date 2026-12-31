import Smooth
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

def dRange (P : Data) (smooth : Bool) : Set ℝ :=
  {d | ∃ f : ℝ→ℝ, Admissible P f ∧ (smooth=true→SmoothAdmissible P f) ∧ D P f=d}

def sRange (P : Data) (smooth : Bool) : Set ℝ :=
  {d | ∃ f : ℝ→ℝ, Admissible P f ∧ (smooth=true→SmoothAdmissible P f) ∧ U P f-D P f=d}

def Z (P : Data) := {z : ℝ | z∈Ioo P.a P.b ∧ P.ν {z}=0}

theorem H_range_closed (P : Data) : IsClosed (H P '' I P) :=
    ((I_compact P).image (H_continuous P)).isClosed

theorem D_in_H_range (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    D P f ∈ H P '' I P := by
  obtain ⟨x,hx,hmin⟩ := (I_compact P).exists_isMinOn (I_nonempty P) (H_continuous P).continuousOn
  obtain ⟨y,hy,hmax⟩ := (I_compact P).exists_isMaxOn (I_nonempty P) (H_continuous P).continuousOn
  have hi : Integrable (H P) (eta P f hf) :=
    carried_continuous_integrable P.hab.le (eta_carried P f hf) (H_continuous P).continuousOn
  have hlo := carried_const_le_integral (eta_carried P f hf) hi (fun z hz=>hmin hz)
  have hhi := carried_integral_le_const (eta_carried P f hf) hi (fun z hz=>hmax hz)
  rw [← D_representation P f hf] at hlo hhi
  simp [Measure.real] at hlo hhi
  have hp : IsPreconnected (H P '' I P) := isPreconnected_Icc.image _ (H_continuous P).continuousOn
  exact hp.ordConnected.out ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨hlo,hhi⟩

theorem dRange_closure (P : Data) (smooth : Bool) :
    closure (dRange P smooth)=H P '' I P := by
  apply le_antisymm
  · exact closure_minimal (fun d ⟨f,hf,_,hd⟩=>hd ▸ D_in_H_range P f hf) (H_range_closed P)
  · have hs : Ioo P.a P.b ⊆ H P ⁻¹' closure (dRange P smooth) := by
      intro z hz
      apply mem_closure_of_tendsto (approx_D_limit P hz)
      exact Eventually.of_forall fun n=>⟨approx P z (eps n),(approx_admissible P z (eps_pos n)).1,
        fun _=>approx_admissible P z (eps_pos n),rfl⟩
    have hh := closure_minimal hs (isClosed_closure.preimage (H_continuous P))
    rw [closure_Ioo (ne_of_lt P.hab)] at hh
    rintro d ⟨z,hz,rfl⟩
    exact hh hz

theorem Z_ae (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    ∀ᵐ z∂eta P f hf,z∈Z P := (eta_carried_open P f hf).and (atoms_ae_avoid P)

theorem Z_nonempty (P : Data) : (Z P).Nonempty := by
  let f := approx P (mid P) 1
  have hf : Admissible P f := (approx_admissible P (mid P) zero_lt_one).1
  exact (Z_ae P f hf).exists

theorem G_nonneg (P : Data) (z : ℝ) : 0≤G P z := by
  unfold G
  exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) measureReal_nonneg)
    (mul_nonneg (sq_nonneg _) measureReal_nonneg)) (ell_pos P).le

theorem G_bound (P : Data) {z : ℝ} (hz : z∈I P) :
    G P z≤2*M P*ell P := by
  have h1 : (z-P.a)^2≤(ell P)^2 := by
    change z∈Icc P.a P.b at hz
    exact (sq_le_sq₀ (sub_nonneg.mpr hz.1) (ell_pos P).le).mpr (by unfold ell; linarith [hz.2])
  have h2 : (P.b-z)^2≤(ell P)^2 := by
    change z∈Icc P.a P.b at hz
    exact (sq_le_sq₀ (sub_nonneg.mpr hz.2) (ell_pos P).le).mpr (by unfold ell; linarith [hz.1])
  have h3 : P.ν.real (Iio z)≤M P := measureReal_mono (subset_univ _)
  have h4 : P.ν.real (Ioi z)≤M P := measureReal_mono (subset_univ _)
  unfold G
  apply (div_le_iff₀ (ell_pos P)).mpr
  calc
    _ ≤ (ell P)^2*M P+(ell P)^2*M P :=
      add_le_add (mul_le_mul h1 h4 measureReal_nonneg (sq_nonneg _))
        (mul_le_mul h2 h3 measureReal_nonneg (sq_nonneg _))
    _ = _ := by ring

theorem G_range_bddBelow (P : Data) : BddBelow (G P '' Z P) := ⟨0,fun _ ⟨z,_,he⟩=>he ▸ G_nonneg P z⟩

theorem surplus_lower_envelope (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    P.s*sInf (G P '' Z P) ≤ U P f-D P f := by
  rw [upper_surplus_representation P f hf]
  apply mul_le_mul_of_nonneg_left _ P.hs.le
  have h := integral_mono_ae (integrable_const (sInf (G P '' Z P))) (G_integrable_eta P f hf)
    ((Z_ae P f hf).mono fun z hz=>csInf_le (G_range_bddBelow P) (mem_image_of_mem _ hz))
  rw [integral_const_mass] at h
  simpa [Measure.real] using h

theorem sRange_nonempty (P : Data) (smooth : Bool) : (sRange P smooth).Nonempty := by
  let f := approx P (mid P) 1
  refine ⟨U P f-D P f,f,(approx_admissible P (mid P) zero_lt_one).1,fun _=>approx_admissible P (mid P) zero_lt_one,rfl⟩

theorem surplus_range_bddBelow (P : Data) (smooth : Bool) : BddBelow (sRange P smooth) :=
  ⟨P.s*sInf (G P '' Z P),fun _ ⟨f,hf,_,he⟩=>he ▸ surplus_lower_envelope P f hf⟩

theorem upper_surplus_infimum (P : Data) (smooth : Bool) :
    sInf (sRange P smooth) = P.s*sInf (G P '' Z P) := by
  apply le_antisymm
  · have hh : sInf (sRange P smooth)/P.s ≤ sInf (G P '' Z P) := by
      apply le_csInf ((Z_nonempty P).image _)
      rintro r ⟨z,hz,rfl⟩
      have hh := approx_surplus_limit P hz.1 hz.2
      have hb : ∀ n : ℕ,sInf (sRange P smooth) ≤ U P (approx P z (eps n))-D P (approx P z (eps n)) :=
        fun n=>csInf_le (surplus_range_bddBelow P smooth)
          ⟨approx P z (eps n),(approx_admissible P z (eps_pos n)).1,fun _=>approx_admissible P z (eps_pos n),rfl⟩
      apply (div_le_iff₀ P.hs).mpr
      rw [mul_comm]
      exact ge_of_tendsto hh (Eventually.of_forall hb)
    have h := (div_le_iff₀ P.hs).mp hh
    linarith [mul_comm P.s (sInf (G P '' Z P))]
  · exact le_csInf (sRange_nonempty P smooth) fun _ ⟨f,hf,_,he⟩=>he ▸ surplus_lower_envelope P f hf

theorem G_source_exact (P : Data) {z : ℝ} (hz : z∈Z P) :
    G P z = ((z-P.a)^2*P.ν.real (Ioc z P.b)+(P.b-z)^2*P.ν.real (Ico P.a z))/ell P := by
  have h1 : P.ν (Ioi z)=P.ν (Ioc z P.b) := by
    apply measure_congr
    filter_upwards [I_carried P] with t ht
    change t∈Icc P.a P.b at ht
    apply propext
    change z<t ↔ z<t ∧ t≤P.b
    simp [ht.2]
  have h2 : P.ν (Iio z)=P.ν (Ico P.a z) := by
    apply measure_congr
    filter_upwards [I_carried P] with t ht
    change t∈Icc P.a P.b at ht
    apply propext
    change t<z ↔ P.a≤t ∧ t<z
    simp [ht.1]
  unfold G Measure.real
  rw [h1,h2]

#print axioms dRange_closure
#print axioms upper_surplus_infimum
end KDC
