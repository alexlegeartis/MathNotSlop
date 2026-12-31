import Lower
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def alpha (P : Data) := P.ν.real {P.a}
noncomputable def beta (P : Data) := P.ν.real {P.b}
noncomputable def endpointCorrection (P : Data) := P.s*ell P*alpha P*beta P/(alpha P+beta P)
theorem alpha_nonneg (P : Data) : 0≤alpha P := measureReal_nonneg
theorem beta_nonneg (P : Data) : 0≤beta P := measureReal_nonneg

theorem G_ge_endpoint (P : Data) {z : ℝ} (hz : z∈Z P) :
    ell P*alpha P*beta P/(alpha P+beta P)≤G P z := by
  have ha := alpha_nonneg P
  have hb := beta_nonneg P
  by_cases hn : alpha P+beta P=0
  · rw [hn,div_zero]; exact G_nonneg P z
  have hp : 0<alpha P+beta P := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hn)
  have h1 : alpha P≤P.ν.real (Iio z) :=
    measureReal_mono (singleton_subset_iff.mpr hz.1.1)
  have h2 : beta P≤P.ν.real (Ioi z) :=
    measureReal_mono (singleton_subset_iff.mpr hz.1.2)
  calc
    ell P*alpha P*beta P/(alpha P+beta P) ≤
        ((z-P.a)^2*beta P+(P.b-z)^2*alpha P)/ell P := by
      apply (div_le_div_iff₀ hp (ell_pos P)).mpr
      have hh := sq_nonneg (beta P*(z-P.a)-alpha P*(P.b-z))
      unfold ell
      nlinarith
    _ ≤ G P z := by
      unfold G
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))) (ell_pos P).le

theorem endpoint_lower_infimum (P : Data) :
    ell P*alpha P*beta P/(alpha P+beta P)≤sInf (G P '' Z P) := by
  apply le_csInf ((Z_nonempty P).image _)
  rintro r ⟨z,hz,rfl⟩
  exact G_ge_endpoint P hz

theorem upper_endpoint_correction (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    endpointCorrection P≤U P f-D P f := by
  have h := mul_le_mul_of_nonneg_left (endpoint_lower_infimum P) P.hs.le
  unfold endpointCorrection
  calc
    _ = P.s*(ell P*alpha P*beta P/(alpha P+beta P)) := by ring
    _ ≤ _ := h.trans (surplus_lower_envelope P f hf)

theorem exists_nonatom_between (P : Data) {x y : ℝ} (hxy : x<y) :
    ∃ z∈Ioo x y,P.ν {z}=0 := by
  by_contra! h
  have hh : Ioo x y ⊆ {z : ℝ | P.ν {z}≠0} := fun z hz=>h z hz
  have h0 := measure_mono_null (μ:=volume) hh ((atoms_countable P.ν).measure_zero volume)
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at h0
  linarith

theorem seq_Z_left (P : Data) :
    ∃ z : ℕ→ℝ,(∀ n,z n∈Z P) ∧ Tendsto z atTop (𝓝 P.a) := by
  have hh (n : ℕ) : ∃ z∈Ioo P.a (min P.b (P.a+eps n)),P.ν {z}=0 :=
    exists_nonatom_between P (lt_min P.hab (by linarith [eps_pos n]))
  choose z hz hn using hh
  have hmem (n : ℕ) : z n∈Z P := ⟨⟨(hz n).1,(hz n).2.trans_le (min_le_left _ _)⟩,hn n⟩
  refine ⟨z,hmem,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x:=P.a))
    (by simpa using (tendsto_const_nhds (x:=P.a)).add eps_limit)
  · exact fun n=>(hz n).1.le
  · exact fun n=>(hz n).2.le.trans (min_le_right _ _)

theorem seq_Z_right (P : Data) :
    ∃ z : ℕ→ℝ,(∀ n,z n∈Z P) ∧ Tendsto z atTop (𝓝 P.b) := by
  have hh (n : ℕ) : ∃ z∈Ioo (max P.a (P.b-eps n)) P.b,P.ν {z}=0 :=
    exists_nonatom_between P (max_lt P.hab (by linarith [eps_pos n]))
  choose z hz hn using hh
  have hmem (n : ℕ) : z n∈Z P := ⟨⟨(le_max_left _ _).trans_lt (hz n).1,(hz n).2⟩,hn n⟩
  refine ⟨z,hmem,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x:=P.b)).sub eps_limit) (tendsto_const_nhds (x:=P.b))
  · exact fun n=>(le_max_right _ _).trans (hz n).1.le
  · exact fun n=>(hz n).2.le

theorem upperK_bound (P : Data) {z : ℝ} (hz : z∈I P) (t : ℝ) :
    ‖upperK P t z‖≤ell P := by
  have h1 : (z-P.a)^2≤(ell P)^2 := by
    change z∈Icc P.a P.b at hz
    exact (sq_le_sq₀ (sub_nonneg.mpr hz.1) (ell_pos P).le).mpr (by unfold ell; linarith [hz.2])
  have h2 : (P.b-z)^2≤(ell P)^2 := by
    change z∈Icc P.a P.b at hz
    exact (sq_le_sq₀ (sub_nonneg.mpr hz.2) (ell_pos P).le).mpr (by unfold ell; linarith [hz.1])
  rw [upperK_eq,Real.norm_eq_abs]
  by_cases h : z<t
  · rw [if_pos h,abs_of_nonneg (div_nonneg (sq_nonneg _) (ell_pos P).le)]
    exact (div_le_iff₀ (ell_pos P)).mpr (by simpa [pow_two] using h1)
  · rw [if_neg h,abs_of_nonneg (div_nonneg (sq_nonneg _) (ell_pos P).le)]
    exact (div_le_iff₀ (ell_pos P)).mpr (by simpa [pow_two] using h2)

theorem G_left_limit_zero (P : Data) {z : ℕ→ℝ} (hZ : ∀ n,z n∈Z P)
    (hz : Tendsto z atTop (𝓝 P.a)) (ha : alpha P=0) :
    Tendsto (fun n=>G P (z n)) atTop (𝓝 0) := by
  have he (n : ℕ) : G P (z n) = ∫ t,upperK P t (z n) ∂P.ν := (upperK_integral P (hZ n).2).symm
  simp_rw [he]
  have h₀ : ∀ᵐ t∂P.ν,t≠P.a := by
    rw [ae_iff]
    simpa using (measureReal_eq_zero_iff (μ:=P.ν)).mp ha
  have hh : Tendsto (fun n=>∫ t,upperK P t (z n) ∂P.ν) atTop (𝓝 (∫ _ : ℝ,0 ∂P.ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>ell P)
    · exact fun n=>(upperK_integrable P (z n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n=>ae_of_all _ (upperK_bound P (Ioo_subset_Icc_self (hZ n).1))
    · filter_upwards [I_carried P,h₀] with t ht htne
      have hlt : P.a<t := lt_of_le_of_ne ht.1 htne.symm
      have hlt' := hz.eventually (gt_mem_nhds hlt)
      have hh := ((hz.sub (tendsto_const_nhds (x:=P.a))).pow 2).div_const (ell P)
      have heq : (fun n=>(z n-P.a)^2/ell P) =ᶠ[atTop] fun n=>upperK P t (z n) := by
        filter_upwards [hlt'] with n hn
        rw [upperK_eq,if_pos hn]
      have hlim := hh.congr' heq
      simpa using hlim
  simpa using hh

theorem G_right_limit_zero (P : Data) {z : ℕ→ℝ} (hZ : ∀ n,z n∈Z P)
    (hz : Tendsto z atTop (𝓝 P.b)) (hb : beta P=0) :
    Tendsto (fun n=>G P (z n)) atTop (𝓝 0) := by
  have he (n : ℕ) : G P (z n) = ∫ t,upperK P t (z n) ∂P.ν := (upperK_integral P (hZ n).2).symm
  simp_rw [he]
  have h₀ : ∀ᵐ t∂P.ν,t≠P.b := by
    rw [ae_iff]
    simpa using (measureReal_eq_zero_iff (μ:=P.ν)).mp hb
  have hh : Tendsto (fun n=>∫ t,upperK P t (z n) ∂P.ν) atTop (𝓝 (∫ _ : ℝ,0 ∂P.ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>ell P)
    · exact fun n=>(upperK_integrable P (z n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n=>ae_of_all _ (upperK_bound P (Ioo_subset_Icc_self (hZ n).1))
    · filter_upwards [I_carried P,h₀] with t ht htne
      have hlt : t<P.b := lt_of_le_of_ne ht.2 htne
      have hlt' := hz.eventually (lt_mem_nhds hlt)
      have hh := (((tendsto_const_nhds (x:=P.b)).sub hz).pow 2).div_const (ell P)
      have heq : (fun n=>(P.b-z n)^2/ell P) =ᶠ[atTop] fun n=>upperK P t (z n) := by
        filter_upwards [hlt'] with n hn
        rw [upperK_eq,if_neg (not_lt_of_ge hn.le)]
      have hlim := hh.congr' heq
      simpa using hlim
  simpa using hh

theorem G_inf_nonneg (P : Data) : 0≤sInf (G P '' Z P) := by
  apply le_csInf ((Z_nonempty P).image _)
  rintro r ⟨z,hz,rfl⟩
  exact G_nonneg P z

theorem G_inf_zero_of_alpha (P : Data) (ha : alpha P=0) : sInf (G P '' Z P)=0 := by
  obtain ⟨z,hZ,hz⟩ := seq_Z_left P
  apply le_antisymm _ (G_inf_nonneg P)
  exact ge_of_tendsto (G_left_limit_zero P hZ hz ha)
    (Eventually.of_forall fun n=>csInf_le (G_range_bddBelow P) (mem_image_of_mem _ (hZ n)))

theorem G_inf_zero_of_beta (P : Data) (hb : beta P=0) : sInf (G P '' Z P)=0 := by
  obtain ⟨z,hZ,hz⟩ := seq_Z_right P
  apply le_antisymm _ (G_inf_nonneg P)
  exact ge_of_tendsto (G_right_limit_zero P hZ hz hb)
    (Eventually.of_forall fun n=>csInf_le (G_range_bddBelow P) (mem_image_of_mem _ (hZ n)))

theorem fixed_upper_sharp_iff (P : Data) (smooth : Bool) :
    sInf (sRange P smooth)=0 ↔ alpha P=0 ∨ beta P=0 := by
  rw [upper_surplus_infimum,mul_eq_zero]
  simp only [P.hs.ne',false_or]
  constructor
  · intro h
    have hh := endpoint_lower_infimum P
    rw [h] at hh
    by_contra! hne
    have ha : 0<alpha P := lt_of_le_of_ne (alpha_nonneg P) hne.1.symm
    have hb : 0<beta P := lt_of_le_of_ne (beta_nonneg P) hne.2.symm
    have hpos := div_pos (mul_pos (mul_pos (ell_pos P) ha) hb) (add_pos ha hb)
    exact (not_lt_of_ge hh) hpos
  · rintro (ha|hb)
    · exact G_inf_zero_of_alpha P ha
    · exact G_inf_zero_of_beta P hb

#print axioms upper_endpoint_correction
#print axioms fixed_upper_sharp_iff
end KDC
