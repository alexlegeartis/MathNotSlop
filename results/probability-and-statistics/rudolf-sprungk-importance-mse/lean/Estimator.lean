import WeakLaw
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def Hseq (W g : ℕ→RV Ω) : ℕ→RV Ω := fun i w=>W i w*g i w
def Zseq (W g : ℕ→RV Ω) : ℕ→RV Ω := fun i w=>W i w*|g i w|
def Vseq (W g : ℕ→RV Ω) (a : ℝ) : ℕ→RV Ω := fun i w=>Zseq W g i w-a
def Wseq (W : ℕ→RV Ω) : ℕ→RV Ω := fun i w=>W i w-1
def errRV (n : ℕ) (W g : ℕ→RV Ω) (fb : RV Ω) : RV Ω :=
  fun w=>estimate n (fun i=>W i w) (fun i=>g i w) (fb w)
def scaledErr (n : ℕ) (W g : ℕ→RV Ω) (fb : RV Ω) : RV Ω := fun w=>Real.sqrt n*errRV n W g fb w

/-- Exact post-conditioning representation of stationary normalized importance samples.
The three conditional identities are integration against the target, not assumptions of any error bound. -/
structure ImpModel (μ : Measure Ω) (F : Hist Ω) (W g : ℕ→RV Ω) (fb : RV Ω) (a B : ℝ) : Prop where
  adaptW : ∀ i, Measurable[F.σ (i+1)] (W i)
  adaptg : ∀ i, Measurable[F.σ (i+1)] (g i)
  nonnegW : ∀ i w,0≤W i w
  boundg : ∀ i w,|g i w|≤B
  nonnegB : 0≤B
  nonnega : 0≤a
  intW : ∀ i,Integrable (W i) μ
  fallback_meas : Measurable fb
  fallback_bound : ∀ w,|fb w|≤B
  fallback_mean : ex μ (fun w=>|fb w|)=a
  zeroH : ∀ i,CondZero μ (F.σ i) (Hseq W g i)
  zeroV : ∀ i,CondZero μ (F.σ i) (Vseq W g a i)
  zeroW : ∀ i,CondZero μ (F.σ i) (Wseq W i)
  law_pair : ∀ i,Measure.map (fun w=>(W i w,g i w)) μ=Measure.map (fun w=>(W 0 w,g 0 w)) μ

variable {F : Hist Ω} {W g : ℕ→RV Ω} {fb : RV Ω} {a B : ℝ}
theorem ImpModel.measW (M : ImpModel μ F W g fb a B) (i : ℕ) : Measurable (W i) :=
  (M.adaptW i).mono (F.le _) le_rfl
theorem ImpModel.measg (M : ImpModel μ F W g fb a B) (i : ℕ) : Measurable (g i) :=
  (M.adaptg i).mono (F.le _) le_rfl

theorem ImpModel.mdsH (M : ImpModel μ F W g fb a B) : MDS μ F (Hseq W g) :=
  ⟨fun i=>(M.adaptW i).mul (M.adaptg i),
    fun i=>integrable_test (M.intW i) (M.measg i) (M.boundg i),M.zeroH⟩
theorem ImpModel.mdsW [IsFiniteMeasure μ] (M : ImpModel μ F W g fb a B) : MDS μ F (Wseq W) :=
  ⟨fun i=>(M.adaptW i).sub measurable_const,fun i=>(M.intW i).sub (integrable_const 1),M.zeroW⟩

theorem abs_Hseq (M : ImpModel μ F W g fb a B) (i : ℕ) (w : Ω) : |Hseq W g i w|=Zseq W g i w := by
  simp [Hseq,Zseq,abs_mul,abs_of_nonneg (M.nonnegW i w)]
theorem ImpModel.mdsV [IsFiniteMeasure μ] (M : ImpModel μ F W g fb a B) : MDS μ F (Vseq W g a) := by
  have hm (i : ℕ) : Measurable[F.σ (i+1)] (fun w=>|g i w|) := by
    have hmAbs : Measurable (fun z:ℝ=>|z|) := continuous_abs.measurable
    exact hmAbs.comp (M.adaptg i)
  refine ⟨fun i=>((M.adaptW i).mul (hm i)).sub measurable_const,?_,M.zeroV⟩
  intro i
  have HI := (M.mdsH.int i).abs.sub (integrable_const a)
  change Integrable (fun w=>|Hseq W g i w|-a) μ at HI
  change Integrable (fun w=>Zseq W g i w-a) μ
  simpa only [abs_Hseq M] using HI

theorem ImpModel.law_transform (M : ImpModel μ F W g fb a B) {φ : ℝ×ℝ→ℝ} (hφ : Measurable φ) :
    SameLaw μ (fun i w=>φ (W i w,g i w)) := by
  intro i
  change Measure.map (φ ∘ fun w=>(W i w,g i w)) μ=
    Measure.map (φ ∘ fun w=>(W 0 w,g 0 w)) μ
  rw [←Measure.map_map hφ ((M.measW i).prodMk (M.measg i)),
    ←Measure.map_map hφ ((M.measW 0).prodMk (M.measg 0)),M.law_pair]
theorem ImpModel.lawH (M : ImpModel μ F W g fb a B) : SameLaw μ (Hseq W g) :=
  M.law_transform (measurable_fst.mul measurable_snd)
theorem ImpModel.lawW (M : ImpModel μ F W g fb a B) : SameLaw μ (Wseq W) :=
  M.law_transform (measurable_fst.sub measurable_const)
theorem ImpModel.lawV (M : ImpModel μ F W g fb a B) : SameLaw μ (Vseq W g a) := by
  have hm : Measurable (fun x:ℝ×ℝ=>|x.2|) := by
    have H : Measurable (fun x:ℝ×ℝ=>‖x.2‖) := measurable_snd.norm
    convert H using 1
    funext x
    exact (Real.norm_eq_abs _).symm
  exact M.law_transform ((measurable_fst.mul hm).sub measurable_const)

theorem sqInt_law {D : ℕ→RV Ω} (hM : ∀ i,Measurable (D i)) (hLaw : SameLaw μ D)
    (hSq : SqInt μ (D 0)) (i : ℕ) : SqInt μ (D i) := by
  refine ⟨hM i,?_⟩
  have H := (integrable_map_measure (μ:=μ) (g:=fun x:ℝ=>x^2)
    (measurable_id.pow_const 2).aestronglyMeasurable (hM 0).aemeasurable).2 hSq.2
  rw [←hLaw i] at H
  exact H.comp_measurable (hM i)

theorem ImpModel.sqH (M : ImpModel μ F W g fb a B) (hSq : SqInt μ (Hseq W g 0)) (i : ℕ) :
    SqInt μ (Hseq W g i) := sqInt_law M.mdsH.meas M.lawH hSq i
theorem ImpModel.sqV [IsFiniteMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) (i : ℕ) : SqInt μ (Vseq W g a i) := by
  have H := sqInt_sub (sqInt_abs (M.sqH hSq i)) (sqInt_const (μ:=μ) a)
  change SqInt μ (fun w=>Zseq W g i w-a)
  simpa only [abs_Hseq M] using H

theorem ImpModel.meanZ [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B) (i : ℕ) :
    ex μ (Zseq W g i)=a := by
  have h := (M.mdsV).mean_zero i
  unfold Vseq at h
  have hi : Integrable (Zseq W g i) μ := by simpa only [abs_Hseq M] using (M.mdsH.int i).abs
  rw [ex_sub hi (integrable_const a),ex_const] at h
  linarith

theorem ImpModel.momentV [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) (i : ℕ) :
    sqMom μ (Vseq W g a i)=sqMom μ (Hseq W g 0)-a^2 := by
  have hz : SqInt μ (Zseq W g i) := by simpa only [abs_Hseq M] using sqInt_abs (M.sqH hSq i)
  have hc : SqInt μ (fun _=>-a) := sqInt_const _
  have HE : sqMom μ (Zseq W g i)=sqMom μ (Hseq W g i) := by
    simpa only [abs_Hseq M] using (sqMom_abs (μ:=μ) (f:=Hseq W g i))
  have HE' : sqMom μ (Hseq W g i)=sqMom μ (Hseq W g 0) := law_sqMom M.mdsH.meas M.lawH i
  have hcross : ex μ (fun w=>Zseq W g i w * -a)= -a*a := by
    rw [show (fun w=>Zseq W g i w * -a)=(fun w=>-a*Zseq W g i w) by funext w; ring,ex_scale,M.meanZ]
  rw [show Vseq W g a i=(fun w=>Zseq W g i w+(-a)) by funext w; simp [Vseq,sub_eq_add_neg],
    sqMom_add hz hc,HE,HE',hcross,show sqMom μ (fun _=>-a)=a^2 by simp [sqMom,ex_const]]
  ring

theorem ImpModel.scaledH_mom [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) {n : ℕ} (hn : 0<n) :
    sqMom μ (scRV n (Hseq W g))=sqMom μ (Hseq W g 0) := by
  rw [square_scaled M.mdsH (M.sqH hSq) hn]
  simp_rw [law_sqMom M.mdsH.meas M.lawH]
  simp [nsmul_eq_mul,Nat.cast_ne_zero.mpr hn.ne']

theorem ImpModel.scaledV_mom [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) {n : ℕ} (hn : 0<n) :
    sqMom μ (scRV n (Vseq W g a))=sqMom μ (Hseq W g 0)-a^2 := by
  rw [square_scaled M.mdsV (M.sqV hSq) hn]
  simp_rw [M.momentV hSq]
  simp only [sum_const,card_range,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

theorem ImpModel.err_meas (M : ImpModel μ F W g fb a B) (n : ℕ) : Measurable (errRV n W g fb) := by
  unfold errRV estimate
  have hw := sumRV_meas M.measW n
  have hh := sumRV_meas M.mdsH.meas n
  exact Measurable.ite (measurableSet_eq_fun hw measurable_const) M.fallback_meas (hh.div hw)
theorem ImpModel.err_bound (M : ImpModel μ F W g fb a B) (n : ℕ) (w : Ω) :
    |errRV n W g fb w|≤B :=
  estimate_bound n M.nonnegB (fun i _=>M.nonnegW i w) (fun i _=>M.boundg i w) (M.fallback_bound w)
theorem ImpModel.err_sqInt [IsFiniteMeasure μ] (M : ImpModel μ F W g fb a B) (n : ℕ) :
    SqInt μ (errRV n W g fb) := sqInt_bounded (M.err_meas n) M.nonnegB (Eventually.of_forall (M.err_bound n))
theorem ImpModel.scaledErr_sqInt [IsFiniteMeasure μ] (M : ImpModel μ F W g fb a B) (n : ℕ) :
    SqInt μ (scaledErr n W g fb) := sqInt_scale _ (M.err_sqInt n)
theorem scaledErr_mom (n : ℕ) (W g : ℕ→RV Ω) (fb : RV Ω) :
    sqMom μ (scaledErr n W g fb)=(n:ℝ)*sqMom μ (errRV n W g fb) := by
  unfold scaledErr
  rw [sqMom_scale,Real.sq_sqrt (by positivity)]
theorem ImpModel.key (M : ImpModel μ F W g fb a B) {n : ℕ} (hn : 0<n) (w : Ω) :
    a*|scaledErr n W g fb w|≤B*(|scRV n (Hseq W g) w|+|scRV n (Vseq W g a) w|) :=
  key_scaled hn M.nonnegB (fun i _=>M.nonnegW i w) (fun i _=>M.boundg i w) (M.fallback_bound w)

theorem ImpModel.finite_bound [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) (ha : 0<a) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*sqMom μ (errRV n W g fb)≤
      B^2/a^2*(Real.sqrt (sqMom μ (Hseq W g 0))+Real.sqrt (sqMom μ (Hseq W g 0)-a^2))^2 := by
  let X := scaledErr n W g fb
  let U := scRV n (Hseq W g)
  let V := scRV n (Vseq W g a)
  have hU := sqInt_scRV (M.sqH hSq) n
  have hV := sqInt_scRV (M.sqV hSq) n
  have hX := M.scaledErr_sqInt n
  have hUV := sqInt_add (sqInt_abs hU) (sqInt_abs hV)
  have H := ex_mono (hX.2.const_mul (a^2)) (hUV.2.const_mul (B^2))
    (Eventually.of_forall fun w=>by
      change a^2*X w^2≤B^2*(|U w|+|V w|)^2
      have hh := M.key hn w
      change a*|X w|≤B*(|U w|+|V w|) at hh
      have H' := pow_le_pow_left₀ (mul_nonneg ha.le (abs_nonneg _)) hh 2
      simpa only [mul_pow,sq_abs] using H')
  change ex μ (fun w=>a^2*X w^2)≤ex μ (fun w=>B^2*(|U w|+|V w|)^2) at H
  rw [ex_scale,ex_scale] at H
  change a^2*sqMom μ X≤B^2*sqMom μ (fun w=>|U w|+|V w|) at H
  have hM : sqMom μ (fun w=>|U w|+|V w|)≤(Real.sqrt (sqMom μ U)+Real.sqrt (sqMom μ V))^2 := by
    rw [sqMom_add (sqInt_abs hU) (sqInt_abs hV),sqMom_abs,sqMom_abs]
    nlinarith [cs_abs hU hV,Real.sq_sqrt (sqMom_nonneg μ U),Real.sq_sqrt (sqMom_nonneg μ V)]
  have H' := H.trans (mul_le_mul_of_nonneg_left hM (sq_nonneg B))
  change a^2*sqMom μ (scaledErr n W g fb)≤B^2*(Real.sqrt (sqMom μ (scRV n (Hseq W g)))+Real.sqrt (sqMom μ (scRV n (Vseq W g a))))^2 at H'
  rw [scaledErr_mom,M.scaledH_mom hSq hn,M.scaledV_mom hSq hn] at H'
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos ha)).2 (by simpa only [mul_comm] using H')

theorem ImpModel.finite_bound_simple [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) (ha : 0<a) {n : ℕ} (hn : 0<n) :
    (n:ℝ)*sqMom μ (errRV n W g fb)≤4*(B/a)^2*sqMom μ (Hseq W g 0) := by
  refine (M.finite_bound hSq ha hn).trans ?_
  let v := sqMom μ (Hseq W g 0)
  have hv : 0≤v := sqMom_nonneg _ _
  have hh : Real.sqrt (v-a^2)≤Real.sqrt v := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  have H := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg (v-a^2)))
    (add_le_add le_rfl hh) 2
  rw [show (Real.sqrt v+Real.sqrt v)^2=4*v by nlinarith [Real.sq_sqrt hv]] at H
  have HH := mul_le_mul_of_nonneg_left H (div_nonneg (sq_nonneg B) (sq_nonneg a))
  simpa only [div_pow] using (show B^2/a^2*(Real.sqrt v+Real.sqrt (v-a^2))^2≤4*(B^2/a^2)*v from HH.trans_eq (by ring))

theorem ImpModel.zero_error [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B) (ha : a=0) (n : ℕ) :
    ∀ᵐ w ∂μ,errRV n W g fb w=0 := by
  have H (i : ℕ) : ∀ᵐ w ∂μ,Hseq W g i w=0 := by
    have HI : Integrable (fun w=>|Hseq W g i w|) μ := (M.mdsH.int i).abs
    have HZ : ex μ (fun w=>|Hseq W g i w|)=0 := by rw [show (fun w=>|Hseq W g i w|)=Zseq W g i by funext w; exact abs_Hseq M i w,M.meanZ,ha]
    have HH := (integral_eq_zero_iff_of_nonneg (fun _=>abs_nonneg _) HI).1 HZ
    filter_upwards [HH] with w hw
    exact abs_eq_zero.1 hw
  have hb : ∀ᵐ w ∂μ,fb w=0 := by
    have HI : Integrable fb μ := integrable_bounded M.fallback_meas (Eventually.of_forall M.fallback_bound)
    have HZ : ex μ (fun w=>|fb w|)=0 := M.fallback_mean.trans ha
    have HH := (integral_eq_zero_iff_of_nonneg (fun _=>abs_nonneg _) HI.abs).1 HZ
    filter_upwards [HH] with w hw
    exact abs_eq_zero.1 hw
  filter_upwards [ae_all_iff.2 H,hb] with w hw hf
  unfold errRV estimate
  split
  · exact hf
  · have H0 : sumN n (fun i=>W i w*g i w)=0 := by
      unfold sumN
      apply sum_eq_zero
      intro i _
      exact hw i
    rw [H0,zero_div]

end RS
