import Atomic
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def bernoulli (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) : Data :=
    twoData base 0 1 (1-ε) ε (I_a base) (I_b base) (sub_nonneg.mpr h1) h0 (by linarith)

theorem bernoulli_mass (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) : M (bernoulli ε h0 h1)=1 := by
  change (atomicMeasure 0 1 (1-ε) ε).real univ=1
  rw [atomicMeasure_mass _ _ _ _ (sub_nonneg.mpr h1) h0]
  ring

theorem bernoulli_bary (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) : bary (bernoulli ε h0 h1)=ε := by
  unfold bary
  rw [bernoulli_mass]
  change (∫ t,t ∂atomicMeasure 0 1 (1-ε) ε)/1=ε
  rw [atomic_integral _ _ _ _ (sub_nonneg.mpr h1) h0]
  ring

theorem bernoulli_variance (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) :
    varianceMass (bernoulli ε h0 h1)=ε*(1-ε) := by
  unfold varianceMass
  rw [bernoulli_bary]
  change (∫ t,(t-ε)^2 ∂atomicMeasure 0 1 (1-ε) ε)=ε*(1-ε)
  rw [atomic_integral _ _ _ _ (sub_nonneg.mpr h1) h0]
  ring

theorem bernoulli_H_lower (ε : ℝ) (h0 : 0≤ε) (h1 : ε≤1) :
    H (bernoulli ε h0 h1) (bernoulli ε h0 h1).a-lower (bernoulli ε h0 h1)=ε := by
  unfold H lower
  rw [bernoulli_mass]
  change 1*((∫ t,|t-0| ∂atomicMeasure 0 1 (1-ε) ε)-1*hfun (bernoulli ε h0 h1) 0) -
    (-1*(∫ t,hfun (bernoulli ε h0 h1) t ∂atomicMeasure 0 1 (1-ε) ε))=ε
  rw [atomic_integral _ _ _ _ (sub_nonneg.mpr h1) h0,atomic_integral _ _ _ _ (sub_nonneg.mpr h1) h0]
  have ha : hfun (bernoulli ε h0 h1) 0=1/2 := by norm_num [hfun,ell,bernoulli,twoData,base]
  have hb : hfun (bernoulli ε h0 h1) 1=1/2 := by norm_num [hfun,ell,bernoulli,twoData,base]
  rw [ha,hb]
  norm_num
  ring

theorem variance_coefficient_optimal (c : ℝ) (hc : 1<c) :
    ∃ P : Data,∃ f : ℝ→ℝ,SmoothAdmissible P f ∧
      D P f-lower P < c*(P.s/ell P*varianceMass P) := by
  let ε := (c-1)/(2*c)
  have hc0 : 0<c := by linarith
  have he0 : 0<ε := div_pos (sub_pos.mpr hc) (by linarith)
  have he1 : ε<1 := (div_lt_iff₀ (by linarith : 0<2*c)).mpr (by linarith)
  have he : c*(1-ε)>1 := by
    unfold ε
    field_simp [hc0.ne',hc0]
    nlinarith
  let P := bernoulli ε he0.le he1.le
  have hvar : varianceMass P=ε*(1-ε) := bernoulli_variance _ _ _
  have hL : H P P.a-lower P=ε := bernoulli_H_lower _ _ _
  have hs : P.s/ell P=1 := by norm_num [P,bernoulli,twoData,base,ell]
  by_contra! h
  have hsub : dRange P true ⊆ Ici (lower P+c*(P.s/ell P*varianceMass P)) := by
    rintro d ⟨f,hf,hsm,rfl⟩
    change lower P+c*(P.s/ell P*varianceMass P)≤D P f
    linarith [h P f (hsm rfl)]
  have hh : H P P.a∈closure (dRange P true) := by
    rw [dRange_closure]
    exact mem_image_of_mem _ (I_a P)
  have hbound := closure_minimal hsub isClosed_Ici hh
  change lower P+c*(P.s/ell P*varianceMass P)≤H P P.a at hbound
  rw [hs,hvar,one_mul] at hbound
  have hbad : ε< c*(ε*(1-ε)) := by nlinarith [mul_pos he0 (sub_pos.mpr he)]
  linarith

theorem original_lower_constant_sharp (c : ℝ) (hc : c<1) :
    ∃ f : ℝ→ℝ,SmoothAdmissible base f ∧ D base f<c*lower base := by
  by_contra! h
  have hs : dRange base true ⊆ Ici (c*lower base) := by
    rintro d ⟨f,hf,hsm,rfl⟩
    exact h f (hsm rfl)
  have hh := (historical_nonzero_sharpness true).2.1
  have hbad := closure_minimal hs isClosed_Ici hh
  change c*lower base≤lower base at hbad
  rw [base_lower] at hbad
  nlinarith

theorem original_upper_constant_sharp (c : ℝ) (hc : c<1) :
    ∃ f : ℝ→ℝ,SmoothAdmissible base f ∧ c*U base f<D base f := by
  by_contra! h
  let S : Set (ℝ×ℝ) := {x | x.1≤c*x.2}
  have hs : pairRange base true ⊆ S := by
    rintro ⟨d,u⟩ ⟨f,hf,hsm,hD,hU⟩
    change d≤c*u
    rw [←hD,←hU]
    exact h f (hsm rfl)
  have hclosed : IsClosed S := isClosed_le continuous_fst (continuous_const.mul continuous_snd)
  have hbad := closure_minimal hs hclosed (historical_nonzero_sharpness true).2.2
  change (1/4:ℝ)≤c*(1/4:ℝ) at hbad
  nlinarith

theorem original_bounds (P : Data) (f : ℝ→ℝ) (hf : Admissible P f) :
    lower P≤D P f ∧ D P f≤U P f := by
  have h := lower_variance_correction P f hf
  have hnon := mul_nonneg (div_nonneg P.hs.le (ell_pos P).le) (variance_nonneg P)
  have h' := surplus_lower_envelope P f hf
  have hnon' := mul_nonneg P.hs.le (G_inf_nonneg P)
  exact ⟨by linarith, by linarith⟩

#print axioms variance_coefficient_optimal
#print axioms original_lower_constant_sharp
#print axioms original_upper_constant_sharp
end KDC
