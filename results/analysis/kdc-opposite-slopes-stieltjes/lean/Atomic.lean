import Upper
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def atomicMeasure (x y u v : ℝ) : Measure ℝ :=
    ENNReal.ofReal u • Measure.dirac x+ENNReal.ofReal v • Measure.dirac y

theorem atomicMeasure_finite (x y u v : ℝ) : IsFiniteMeasure (atomicMeasure x y u v) := by
  constructor
  unfold atomicMeasure
  simp [Measure.add_apply,Measure.smul_apply,ENNReal.add_lt_top]

theorem atomicMeasure_mass (x y u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    (atomicMeasure x y u v).real univ=u+v := by
  unfold atomicMeasure Measure.real
  simp [Measure.add_apply,Measure.smul_apply,ENNReal.toReal_add,ENNReal.toReal_ofReal,hu,hv]

theorem atomicMeasure_carried {a b x y u v : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
    ∀ᵐ t∂atomicMeasure x y u v,t∈Icc a b := by
  unfold atomicMeasure
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff (p:=fun t=>t∈Icc a b) measurableSet_Icc).mpr hx) _,
    Measure.ae_smul_measure ((ae_dirac_iff (p:=fun t=>t∈Icc a b) measurableSet_Icc).mpr hy) _⟩

noncomputable def twoData (P : Data) (x y u v : ℝ) (hx : x∈I P) (hy : y∈I P)
    (hu : 0≤u) (hv : 0≤v) (hp : 0<u+v) : Data where
  a := P.a
  b := P.b
  s := P.s
  hab := P.hab
  hs := P.hs
  ν := atomicMeasure x y u v
  finite := atomicMeasure_finite _ _ _ _
  carried := atomicMeasure_carried hx hy
  mass_pos := by rwa [atomicMeasure_mass x y u v hu hv]

theorem atomic_integral (x y u v : ℝ) (hu : 0≤u) (hv : 0≤v) (f : ℝ→ℝ) :
    (∫ t,f t ∂atomicMeasure x y u v)=u*f x+v*f y := by
  unfold atomicMeasure
  have hx : Integrable f (ENNReal.ofReal u • Measure.dirac x) :=
    (integrable_dirac (a:=x) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hy : Integrable f (ENNReal.ofReal v • Measure.dirac y) :=
    (integrable_dirac (a:=y) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hx hy]
  simp [hu,hv,smul_eq_mul,ENNReal.toReal_ofReal]

theorem atomic_real (x y u v : ℝ) (hu : 0≤u) (hv : 0≤v) (S : Set ℝ) :
    (atomicMeasure x y u v).real S = (if x∈S then u else 0)+(if y∈S then v else 0) := by
  classical
  unfold atomicMeasure Measure.real
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  by_cases hx : x∈S <;> by_cases hy : y∈S <;>
    simp [Measure.dirac_apply,Set.indicator,hu,hv,hx,hy,ENNReal.toReal_add,ENNReal.ofReal_ne_top]

theorem atomic_endpoint_optimal_positive (P : Data) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hp : 0<u+v) (smooth : Bool) :
    ∃ Q : Data, Q.a=P.a ∧ Q.b=P.b ∧ Q.s=P.s ∧ alpha Q=u ∧ beta Q=v ∧
      sInf (sRange Q smooth)=endpointCorrection Q := by
  let Q := twoData P P.a P.b u v (I_a P) (I_b P) hu hv hp
  have hA : alpha Q=u := by
    change (atomicMeasure P.a P.b u v).real {P.a}=u
    rw [atomic_real _ _ _ _ hu hv]
    simp [P.hab.ne']
  have hB : beta Q=v := by
    change (atomicMeasure P.a P.b u v).real {P.b}=v
    rw [atomic_real _ _ _ _ hu hv]
    simp [P.hab.ne]
  refine ⟨Q,rfl,rfl,rfl,hA,hB,?_⟩
  rcases hu.eq_or_lt with h0|hu'
  · have hh := (fixed_upper_sharp_iff Q smooth).mpr (Or.inl (hA.trans h0.symm))
    rw [hh]
    simp [endpointCorrection,hA,h0.symm]
  rcases hv.eq_or_lt with h0|hv'
  · have hh := (fixed_upper_sharp_iff Q smooth).mpr (Or.inr (hB.trans h0.symm))
    rw [hh]
    simp [endpointCorrection,hB,h0.symm]
  let z := (u*P.b+v*P.a)/(u+v)
  have hz : z∈Ioo P.a P.b := by
    constructor
    · apply (lt_div_iff₀ hp).mpr
      nlinarith [mul_pos hu' (sub_pos.mpr P.hab)]
    · apply (div_lt_iff₀ hp).mpr
      nlinarith [mul_pos hv' (sub_pos.mpr P.hab)]
  have hz0 : Q.ν {z}=0 := by
    change atomicMeasure P.a P.b u v {z}=0
    exact (measureReal_eq_zero_iff (μ:=Q.ν)).mp (by
      change (atomicMeasure P.a P.b u v).real {z}=0
      rw [atomic_real _ _ _ _ hu hv]
      simp [hz.1.ne,hz.2.ne'])
  have hzZ : z∈Z Q := ⟨hz,hz0⟩
  have h1 : Q.ν.real (Iio z)=u := by
    change (atomicMeasure P.a P.b u v).real (Iio z)=u
    rw [atomic_real _ _ _ _ hu hv]
    simp [hz.1,not_lt_of_ge hz.2.le]
  have h2 : Q.ν.real (Ioi z)=v := by
    change (atomicMeasure P.a P.b u v).real (Ioi z)=v
    rw [atomic_real _ _ _ _ hu hv]
    simp [hz.2,not_lt_of_ge hz.1.le]
  have he : G Q z=ell Q*u*v/(u+v) := by
    unfold G
    rw [h1,h2]
    change ((z-P.a)^2*v+(P.b-z)^2*u)/ell P=ell P*u*v/(u+v)
    unfold z ell
    field_simp [ne_of_gt hp,ne_of_gt (sub_pos.mpr P.hab)]
    ring
  have hl := endpoint_lower_infimum Q
  rw [hA,hB] at hl
  have hh := csInf_le (G_range_bddBelow Q) (mem_image_of_mem (G Q) hzZ)
  rw [he] at hh
  have hinf := le_antisymm hh hl
  rw [upper_surplus_infimum,hinf,endpointCorrection,hA,hB]
  ring

theorem atomic_endpoint_optimal_zero (P : Data) (smooth : Bool) :
    ∃ Q : Data, Q.a=P.a ∧ Q.b=P.b ∧ Q.s=P.s ∧ alpha Q=0 ∧ beta Q=0 ∧
      sInf (sRange Q smooth)=endpointCorrection Q := by
  have hx : mid P∈Ioo P.a P.b := by
    unfold mid; constructor <;> linarith [P.hab]
  let Q := twoData P (mid P) (mid P) 1 0 (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx) (by norm_num) (by norm_num) (by norm_num)
  have hA : alpha Q=0 := by
    change (atomicMeasure (mid P) (mid P) 1 0).real {P.a}=0
    rw [atomic_real _ _ _ _ zero_le_one le_rfl]
    simp [hx.1.ne']
  have hB : beta Q=0 := by
    change (atomicMeasure (mid P) (mid P) 1 0).real {P.b}=0
    rw [atomic_real _ _ _ _ zero_le_one le_rfl]
    simp [hx.2.ne]
  refine ⟨Q,rfl,rfl,rfl,hA,hB,?_⟩
  rw [(fixed_upper_sharp_iff Q smooth).mpr (Or.inl hA),endpointCorrection,hA,hB]
  simp

theorem endpoint_correction_optimal (P : Data) (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (smooth : Bool) :
    ∃ Q : Data,Q.a=P.a ∧ Q.b=P.b ∧ Q.s=P.s ∧ alpha Q=u ∧ beta Q=v ∧
      sInf (sRange Q smooth)=endpointCorrection Q := by
  by_cases hp : 0<u+v
  · exact atomic_endpoint_optimal_positive P hu hv hp smooth
  · have hu0 : u=0 := by linarith
    have hv0 : v=0 := by linarith
    rw [hu0,hv0]
    exact atomic_endpoint_optimal_zero P smooth

noncomputable def base : Data where
  a := 0
  b := 1
  s := 1
  hab := zero_lt_one
  hs := zero_lt_one
  ν := Measure.dirac (3/4 : ℝ)
  finite := inferInstance
  carried := (ae_dirac_iff (p:=fun t : ℝ=>t∈Icc 0 1) measurableSet_Icc).mpr (by norm_num)
  mass_pos := by simp [Measure.real]

theorem base_pointMass : PointMass base := by
  refine ⟨3/4,by norm_num [I,base],?_⟩
  change ∀ᵐ t∂Measure.dirac (3/4:ℝ),t=3/4
  exact ae_eq_dirac (fun t:ℝ=>t)

theorem base_lower : lower base= -(5/16 : ℝ) := by
  unfold lower hfun ell
  simp [base]
  norm_num

theorem base_H_a : H base base.a=1/4 := by
  unfold H hfun ell M
  simp [base,Measure.real]
  norm_num

theorem base_alpha_zero : alpha base=0 := by
  change (Measure.dirac (3/4:ℝ)).real {0}=0
  simp [Measure.real]

theorem base_H_interior : H base (3/4)=lower base := by
  apply H_at_pointMass
  change ∀ᵐ t∂Measure.dirac (3/4:ℝ),t=3/4
  exact ae_eq_dirac (fun t:ℝ=>t)

def pairRange (P : Data) (smooth : Bool) : Set (ℝ×ℝ) :=
  {(d,u) | ∃ f : ℝ→ℝ, Admissible P f ∧ (smooth=true→SmoothAdmissible P f) ∧ D P f=d ∧ U P f=u}

theorem H_G_pair_mem (P : Data) (smooth : Bool) {z : ℝ} (hz : z∈Z P) :
    (H P z,H P z+P.s*G P z)∈closure (pairRange P smooth) := by
  have hD := approx_D_limit P hz.1
  have hS := approx_surplus_limit P hz.1 hz.2
  have hU : Tendsto (fun n=>U P (approx P z (eps n))) atTop (𝓝 (H P z+P.s*G P z)) := by
    simpa using hD.add hS
  apply mem_closure_of_tendsto (hD.prodMk_nhds hU)
  exact Eventually.of_forall fun n=>⟨approx P z (eps n),(approx_admissible P z (eps_pos n)).1,fun _=>approx_admissible P z (eps_pos n),rfl,rfl⟩

theorem historical_nonzero_sharpness (smooth : Bool) :
    lower base<0 ∧ lower base∈closure (dRange base smooth) ∧
      ((1/4 : ℝ),(1/4 : ℝ)) ∈ closure (pairRange base smooth) := by
  refine ⟨by rw [base_lower]; norm_num,(fixed_lower_sharp_iff base smooth).mpr base_pointMass,?_⟩
  obtain ⟨z,hZ,hz⟩ := seq_Z_left base
  have hD := (H_continuous base).continuousAt.tendsto.comp hz
  have hG := G_left_limit_zero base hZ hz base_alpha_zero
  have hh : Tendsto (fun n=>(H base (z n),H base (z n)+base.s*G base (z n))) atTop
      (𝓝 (H base base.a,H base base.a)) := by
    simpa [Function.comp_def] using hD.prodMk_nhds (hD.add ((tendsto_const_nhds (x:=base.s)).mul hG))
  rw [← base_H_a]
  exact isClosed_closure.mem_of_tendsto hh (Eventually.of_forall fun n=>H_G_pair_mem base smooth (hZ n))

#print axioms endpoint_correction_optimal
#print axioms historical_nonzero_sharpness
end
end KDC
