import SmoothIntegrator
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

-- An arbitrary monotone integrator, including an arbitrary choice of its
-- value inside each jump. The right-regularized function defines its measure.
def uClip (P : Data) (u : ℝ→ℝ) (t : ℝ) := u (clip P.a P.b t)
theorem uClip_mono (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    Monotone (uClip P u) :=
  fun x y h=>hu (clip_mem P.hab.le x) (clip_mem P.hab.le y) (clip_mono _ _ h)
theorem uClip_eq (P : Data) (u : ℝ→ℝ) {x : ℝ} (hx : x∈I P) :
    uClip P u x=u x := by simp [uClip,clip_eq hx]
theorem uClip_left (P : Data) (u : ℝ→ℝ) {x : ℝ} (hx : x≤P.a) :
    uClip P u x=u P.a := by unfold uClip clip; rw [min_eq_right (hx.trans P.hab.le),max_eq_left hx]
theorem uClip_right (P : Data) (u : ℝ→ℝ) {x : ℝ} (hx : P.b≤x) :
    uClip P u x=u P.b := by unfold uClip clip; rw [min_eq_left hx,max_eq_right P.hab.le]

noncomputable def uReg (P : Data) (u : ℝ→ℝ) (x : ℝ) :=
  rightLim (uClip P u) x-u P.a

theorem uReg_mono (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    Monotone (uReg P u) :=
  fun _ _ h=>sub_le_sub_right ((uClip_mono P u hu).rightLim h) _

theorem uReg_nonneg (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) (t : ℝ) :
    0≤uReg P u t := by
  have hh := hu (I_a P) (clip_mem P.hab.le t) (clip_mem P.hab.le t).1
  unfold uReg
  exact sub_nonneg.mpr (hh.trans ((uClip_mono P u hu).le_rightLim le_rfl))

theorem uReg_left (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) {x : ℝ}
    (hx : x<P.a) : uReg P u x=0 := by
  obtain ⟨y,hxy,hya⟩ := exists_between hx
  have hh := (uClip_mono P u hu).rightLim_le hxy
  rw [uClip_left P u hya.le] at hh
  exact le_antisymm (sub_nonpos.mpr hh) (uReg_nonneg P u hu x)

theorem uReg_right (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) {x : ℝ}
    (hx : P.b≤x) : uReg P u x=u P.b-u P.a := by
  obtain ⟨y,hy⟩ := exists_gt x
  have hh := (uClip_mono P u hu).rightLim_le hy
  have hl := (uClip_mono P u hu).le_rightLim (le_refl x)
  rw [uClip_right P u hx] at hl
  rw [uClip_right P u (hx.trans hy.le)] at hh
  unfold uReg
  rw [le_antisymm hh hl]

noncomputable def uSt (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) : StieltjesFunction ℝ :=
  ⟨uReg P u,uReg_mono P u hu,fun x=>
    (continuousWithinAt_rightLim_Ici ((uClip_mono P u hu).tendsto_rightLim x)).sub continuousWithinAt_const⟩

theorem uSt_bot (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    Tendsto (uSt P u hu) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot P.a] with x hx
  exact (uReg_left P u hu hx).symm

theorem uSt_top (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    Tendsto (uSt P u hu) atTop (𝓝 (u P.b-u P.a)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop P.b] with x hx
  exact (uReg_right P u hu hx).symm

theorem uSt_leftLim_a (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    leftLim (uSt P u hu) P.a=0 := by
  apply leftLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a:=P.a) (s:=Iio P.a)] with t ht
  exact (uReg_left P u hu ht).symm

noncomputable def uMeasure (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :=
  (uSt P u hu).measure

theorem uMeasure_univ (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    uMeasure P u hu univ=ENNReal.ofReal (u P.b-u P.a) := by
  unfold uMeasure
  rw [StieltjesFunction.measure_univ _ (uSt_bot P u hu) (uSt_top P u hu),sub_zero]

instance (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) : IsFiniteMeasure (uMeasure P u hu) :=
  ⟨by rw [uMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

theorem uMeasure_carried (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) :
    ∀ᵐ t∂uMeasure P u hu,t∈I P := by
  have h1 : uMeasure P u hu (Iio P.a)=0 := by
    unfold uMeasure
    rw [StieltjesFunction.measure_Iio _ (uSt_bot P u hu),uSt_leftLim_a,sub_zero,ENNReal.ofReal_zero]
  have h2 : uMeasure P u hu (Ioi P.b)=0 := by
    unfold uMeasure
    rw [StieltjesFunction.measure_Ioi _ (uSt_top P u hu)]
    change ENNReal.ofReal (u P.b-u P.a-uReg P u P.b)=0
    rw [uReg_right P u hu le_rfl,sub_self,ENNReal.ofReal_zero]
  have he1 : ∀ᵐ t∂uMeasure P u hu,P.a≤t := by
    rw [ae_iff]
    rw [show {t : ℝ | ¬P.a≤t}=Iio P.a by ext t; simp [not_le] ]
    exact h1
  have he2 : ∀ᵐ t∂uMeasure P u hu,t≤P.b := by
    rw [ae_iff]
    rw [show {t : ℝ | ¬t≤P.b}=Ioi P.b by ext t; simp [not_le] ]
    exact h2
  exact he1.and he2

noncomputable def dataOfIntegrator (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) : Data where
  a := P.a
  b := P.b
  s := P.s
  hab := P.hab
  hs := P.hs
  ν := uMeasure P u hu
  finite := inferInstance
  carried := uMeasure_carried P u hu
  mass_pos := by
    unfold Measure.real
    rw [uMeasure_univ,ENNReal.toReal_ofReal (sub_nonneg.mpr hm.le)]
    exact sub_pos.mpr hm

theorem dataOfIntegrator_mass (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) : M (dataOfIntegrator P u hu hm)=u P.b-u P.a := by
  change (uMeasure P u hu).real univ=_
  rw [Measure.real,uMeasure_univ,ENNReal.toReal_ofReal (sub_nonneg.mpr hm.le)]

theorem uMeasure_Iic (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) (x : ℝ) :
    (uMeasure P u hu).real (Iic x)=uReg P u x := by
  rw [Measure.real,uMeasure,StieltjesFunction.measure_Iic _ (uSt_bot P u hu)]
  change (ENNReal.ofReal (uReg P u x-0)).toReal=_
  rw [sub_zero,ENNReal.toReal_ofReal (uReg_nonneg P u hu x)]

theorem uReg_leftLim_le_u (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P)) {x : ℝ} (hx : x∈I P) :
    leftLim (uSt P u hu) x≤u x-u P.a := by
  apply le_of_tendsto ((uReg_mono P u hu).tendsto_leftLim x)
  filter_upwards [self_mem_nhdsWithin (a:=x) (s:=Iio x)] with y hy
  unfold uReg
  rw [← uClip_eq P u hx]
  exact sub_le_sub_right ((uClip_mono P u hu).rightLim_le hy) _

theorem integrator_discrepancy (P : Data) (u : ℝ→ℝ) (hu : MonotoneOn u (I P))
    (hm : u P.a<u P.b) {x : ℝ} (hx : x∈I P) :
    0≤cumulative (dataOfIntegrator P u hu hm) x-(u x-u P.a) ∧
    cumulative (dataOfIntegrator P u hu hm) x-(u x-u P.a)≤(uMeasure P u hu).real {x} := by
  change 0≤(if x≤P.a then 0 else (uMeasure P u hu).real (Iic x))-(u x-u P.a) ∧
    (if x≤P.a then 0 else (uMeasure P u hu).real (Iic x))-(u x-u P.a)≤(uMeasure P u hu).real {x}
  by_cases h : x≤P.a
  · have he : x=P.a := le_antisymm h hx.1
    rw [if_pos h,he,sub_self,sub_zero]
    exact ⟨le_rfl,measureReal_nonneg⟩
  rw [if_neg h,uMeasure_Iic]
  have h1 : u x-u P.a≤uReg P u x := by
    unfold uReg
    rw [← uClip_eq P u hx]
    exact sub_le_sub_right ((uClip_mono P u hu).le_rightLim le_rfl) _
  have h2 := uReg_leftLim_le_u P u hu hx
  have h3 : (uMeasure P u hu).real {x}=uReg P u x-leftLim (uSt P u hu) x := by
    rw [Measure.real,uMeasure,StieltjesFunction.measure_singleton]
    apply ENNReal.toReal_ofReal
    exact sub_nonneg.mpr ((uReg_mono P u hu).leftLim_le le_rfl)
  rw [h3]
  exact ⟨sub_nonneg.mpr h1,by linarith⟩

#print axioms dataOfIntegrator_mass
#print axioms integrator_discrepancy
end KDC
