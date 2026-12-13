import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! ## CapSupport -/
open Real
namespace ConversePlank

noncomputable def capFlow (c h : ℝ) : ℝ := cos (max (arccos c - h) 0)

theorem rotated_cap_support (z y c h : ℝ) (hd : z ^ 2 + y ^ 2 ≤ 1) (hz : z ≤ c)
    (hh : 0 ≤ h) (hhπ : h ≤ π) :
    z * cos h + y * sin h ≤ capFlow c h := by
  have hn : 0 ≤ 1 - z^2 := by nlinarith only [hd, sq_nonneg y]
  have hzlo : -1 ≤ z := by nlinarith only [hn]
  have hzhi : z ≤ 1 := by nlinarith only [hn]
  have hy : y ≤ √(1 - z^2) := by
    by_contra! h
    have := Real.sq_sqrt hn
    nlinarith [Real.sqrt_nonneg (1-z^2)]
  have hs := sin_nonneg_of_nonneg_of_le_pi hh hhπ
  have hb : z * cos h + y * sin h ≤ cos (arccos z - h) := by
    rw [cos_sub, cos_arccos hzlo hzhi, sin_arccos]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hy hs) _
  unfold capFlow
  by_cases hc : arccos c ≤ h
  · rw [max_eq_right (sub_nonpos.mpr hc), cos_zero]
    exact hb.trans (cos_le_one _)
  · have hc' : h ≤ arccos c := le_of_lt (lt_of_not_ge hc)
    have hzc : arccos c ≤ arccos z := arccos_le_arccos hz
    rw [max_eq_left (sub_nonneg.mpr hc')]
    exact hb.trans (cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hc')
      (by linarith [arccos_le_pi z]) (sub_le_sub_right hzc h))

theorem capFlow_comp {c h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) :
    capFlow (capFlow c h) k = capFlow c (h+k) := by
  unfold capFlow
  rw [arccos_cos (le_max_right _ _) (max_le (by linarith [arccos_le_pi c]) (le_of_lt pi_pos))]
  congr 1
  by_cases hch : 0 ≤ arccos c - h
  · rw [max_eq_left hch]
    congr 1
    ring
  · have hch' : arccos c - h ≤ 0 := le_of_lt (lt_of_not_ge hch)
    rw [max_eq_right hch', max_eq_right (by linarith : 0-k ≤ 0),
      max_eq_right (by linarith : arccos c - (h+k) ≤ 0)]

end ConversePlank

/-! ## CapFlowIntegral -/
open Real Set
namespace ConversePlank

theorem hasDerivAt_capFlow_sin (c h : ℝ) :
    HasDerivAt (capFlow c) (sin (max (arccos c - h) 0)) h := by
  let a := arccos c
  have ha : HasDerivAt (fun t : ℝ => cos (a-t)) (sin (a-h)) h := by
    simpa using ((hasDerivAt_id h).const_sub a).cos
  change HasDerivAt (capFlow c) (sin (max (a-h) 0)) h
  rcases lt_trichotomy h a with hh | hh | hh
  · rw [max_eq_left (sub_nonneg.mpr hh.le)]
    apply ha.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hh] with t ht
    exact congrArg cos (max_eq_left (sub_nonneg.mpr (le_of_lt ht)))
  · subst h
    rw [sub_self, max_self, sin_zero]
    have hl : HasDerivWithinAt (capFlow c) 0 (Iic a) a := by
      have hh' : HasDerivAt (fun t : ℝ => cos (a-t)) 0 a := by simpa using ha
      apply hh'.hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
      intro t ht
      exact congrArg cos (max_eq_left (sub_nonneg.mpr ht))
    have hr : HasDerivWithinAt (capFlow c) 0 (Ici a) a := by
      apply (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro t ht
      change cos (max (a-t) 0)=1
      rw [max_eq_right (sub_nonpos.mpr ht), cos_zero]
    have H := hl.union hr
    rw [show Iic a ∪ Ici a = (univ : Set ℝ) by ext t; simp] at H
    exact hasDerivWithinAt_univ.mp H
  · rw [max_eq_right (sub_nonpos.mpr hh.le), sin_zero]
    apply (hasDerivAt_const h (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hh] with t ht
    change cos (max (a-t) 0)=1
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt ht)), cos_zero]

theorem hasDerivAt_capFlow (c h : ℝ) (hh : 0 ≤ h) :
    HasDerivAt (capFlow c) (√(1 - capFlow c h ^ 2)) h := by
  convert hasDerivAt_capFlow_sin c h using 1
  unfold capFlow
  symm
  exact sin_eq_sqrt_one_sub_cos_sq (le_max_right _ _)
    (max_le (by linarith [arccos_le_pi c]) pi_pos.le)


theorem capFlow_variation (c h : ℝ) (hc₁ : -1 ≤ c) (hc₂ : c ≤ 1) (hh : 0 ≤ h) :
    (∫ t in (0:ℝ)..h, √(1-capFlow c t ^ 2)) = capFlow c h - c := by
  have he : capFlow c 0 = c := by
    unfold capFlow
    rw [sub_zero, max_eq_left (arccos_nonneg c), cos_arccos hc₁ hc₂]
  calc
    _ = capFlow c h - capFlow c 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [uIcc_of_le hh] at ht
        exact hasDerivAt_capFlow c t ht.1
      · have hcont : Continuous fun t : ℝ => capFlow c t :=
          continuous_cos.comp ((continuous_const.sub continuous_id).max continuous_const)
        exact (continuous_sqrt.comp (continuous_const.sub (hcont.pow 2))).intervalIntegrable _ _
    _ = _ := by rw [he]

end ConversePlank

/-! ## CapJensen -/
open Set MeasureTheory Real
namespace ConversePlank

noncomputable def capSpeed (x : ℝ) : ℝ := √(1 - x^2)

theorem speed_concave : ConcaveOn ℝ (Icc (-1:ℝ) 1) capSpeed := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2, mul_nonneg (by linarith [hx.1] : 0 ≤ x+1) (by linarith [hx.2] : 0 ≤ 1-x)]
  have hy0 : 0 ≤ 1 - y^2 := by nlinarith [hy.1, hy.2, mul_nonneg (by linarith [hy.1] : 0 ≤ y+1) (by linarith [hy.2] : 0 ≤ 1-y)]
  have hxs : capSpeed x ^ 2 = 1 - x^2 := sq_sqrt hx0
  have hys : capSpeed y ^ 2 = 1 - y^2 := sq_sqrt hy0
  have hxys : x*y + capSpeed x*capSpeed y ≤ 1 := by
    nlinarith only [hxs, hys, sq_nonneg (x-y), sq_nonneg (capSpeed x-capSpeed y)]
  have hs : (a*x + b*y)^2 + (a*capSpeed x + b*capSpeed y)^2 ≤ 1 := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb)
      (show x*y + capSpeed x*capSpeed y - 1 ≤ 0 by linarith)
    nlinarith only [hh, congrArg (fun z : ℝ => z^2) hab,
      congrArg (fun z : ℝ => a^2*z) hxs, congrArg (fun z : ℝ => b^2*z) hys]
  have hr : 0 ≤ 1-(a*x+b*y)^2 := by nlinarith only [hs, sq_nonneg (a*capSpeed x+b*capSpeed y)]
  have hq : capSpeed (a*x+b*y)^2 = 1-(a*x+b*y)^2 := sq_sqrt hr
  have hq2 : 0 ≤ capSpeed (a*x+b*y) := sqrt_nonneg _
  have hw : 0 ≤ a*capSpeed x+b*capSpeed y :=
    add_nonneg (mul_nonneg ha (sqrt_nonneg _)) (mul_nonneg hb (sqrt_nonneg _))
  nlinarith [hs, hq]

theorem averaged_cap_speed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : Ω → ℝ} (hc : ∀ᵐ s ∂μ, c s ∈ Icc (-1:ℝ) 1)
    (hi : Integrable c μ) (hj : Integrable (capSpeed ∘ c) μ) :
    (∫ s, capSpeed (c s) ∂μ) ≤ capSpeed (∫ s, c s ∂μ) := by
  have hcont : Continuous capSpeed :=
    continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact speed_concave.le_map_integral hcont.continuousOn isClosed_Icc hc hi hj

end ConversePlank

/-! ## CapPhase -/
open Set MeasureTheory Real
open scoped BigOperators ENNReal
namespace ConversePlank

def phaseHits (P θ t : ℝ) : Set ℝ :=
  Ioc (max 0 (θ-t)) θ ∪ Ioc (θ-t+P) P

theorem phaseHits_lift {P θ t : ℝ}
    (hθ₀ : 0 ≤ θ) (hθP : θ ≤ P) (htP : t ≤ P) :
    phaseHits P θ t = Ioc 0 P ∩ (Ioc (θ-t) θ ∪ Ioc (θ-t+P) (θ+P)) := by
  ext s
  simp only [phaseHits, mem_union, mem_inter_iff, mem_Ioc, max_lt_iff]
  constructor
  · rintro (⟨⟨h0,h1⟩,h2⟩ | ⟨h1,h2⟩)
    · exact ⟨⟨h0,h2.trans hθP⟩, Or.inl ⟨h1,h2⟩⟩
    · exact ⟨⟨by linarith,h2⟩, Or.inr ⟨h1, by linarith⟩⟩
  · rintro ⟨⟨h0,hP⟩, ⟨h1,h2⟩ | ⟨h1,_⟩⟩
    · exact Or.inl ⟨⟨h0,h1⟩,h2⟩
    · exact Or.inr ⟨h1,hP⟩

theorem phaseHits_subset {P θ t : ℝ}
    (hθ₀ : 0 ≤ θ) (hθP : θ ≤ P) (htP : t ≤ P) :
    phaseHits P θ t ⊆ Ioc 0 P := by
  rw [phaseHits_lift hθ₀ hθP htP]
  exact inter_subset_left

theorem phaseHits_measure {P θ t : ℝ}
    (hθ₀ : 0 ≤ θ) (ht₀ : 0 ≤ t) (htP : t ≤ P) :
    volume.real (phaseHits P θ t) = t := by
  have hd : Disjoint (Ioc (max 0 (θ-t)) θ) (Ioc (θ-t+P) P) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzp
    linarith only [hz.2, hzp.1, htP]
  rw [phaseHits, measureReal_union hd measurableSet_Ioc
    measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne, volume_real_Ioc, volume_real_Ioc]
  by_cases hh : t ≤ θ
  · rw [max_eq_right (sub_nonneg.mpr hh), max_eq_right (by linarith : P-(θ-t+P) ≤ 0)]
    rw [max_eq_left (by linarith : 0 ≤ θ-(θ-t))]
    ring
  · have hh' : θ ≤ t := (lt_of_not_ge hh).le
    rw [max_eq_left (sub_nonpos.mpr hh'), sub_zero, max_eq_left hθ₀,
      max_eq_left (by linarith : 0 ≤ P-(θ-t+P))]
    ring

theorem phaseHits_finite {P θ t : ℝ} : volume (phaseHits P θ t) ≠ ∞ := by
  exact (measure_union_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne

theorem integrated_jump_width {ι : Type*} (I : Finset ι) {P t : ℝ}
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (ht₀ : 0 ≤ t) (htP : t ≤ P) :
    (∫ s : ℝ, ∑ i ∈ I, (phaseHits P (θ i) t).indicator (fun _ => w i) s)
      = t * ∑ i ∈ I, w i := by
  have hm (i : ι) : MeasurableSet (phaseHits P (θ i) t) :=
    measurableSet_Ioc.union measurableSet_Ioc
  rw [integral_finsetSum I]
  · simp only [integral_indicator_const _ (hm _), smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [phaseHits_measure (hθ₀ i hi) ht₀ htP]
  · intro i hi
    rw [integrable_indicator_iff (hm i)]
    exact integrableOn_const phaseHits_finite

end ConversePlank

/-! ## CapAverage -/
open Set MeasureTheory Real
namespace ConversePlank

/-- Average the exact flow-and-jump equation and use Jensen on the drift.
Actual measurability and the per-phase recursion are separate from this step. -/
theorem average_sweep_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {t a : ℝ} (ht : 0 ≤ t)
    (state : Ω → ℝ → ℝ) (jump : Ω → ℝ)
    (hj : Integrable jump μ) (hc : Integrable (fun s => state s t) μ)
    (hk : Integrable (fun p : Ω × ℝ => capSpeed (state p.1 p.2))
      (μ.prod (volume.restrict (Ioc 0 t))))
    (heq : ∀ᵐ s ∂μ, state s t = 1 - jump s + ∫ v in Ioc 0 t, capSpeed (state s v))
    (hjump : (∫ s, jump s ∂μ) = a*t)
    (hstate : ∀ᵐ v : ℝ ∂volume.restrict (Ioc 0 t),
      (∀ᵐ s ∂μ, state s v ∈ Icc (-1:ℝ) 1) ∧ Integrable (fun s => state s v) μ)
    (hmean : IntegrableOn (fun v => capSpeed (∫ s, state s v ∂μ)) (Ioc 0 t)) :
    (∫ s, state s t ∂μ) ≤ 1 - a*t +
      ∫ v in Ioc 0 t, capSpeed (∫ s, state s v ∂μ) := by
  let ν := volume.restrict (Ioc (0:ℝ) t)
  have heq' : (∫ s, state s t ∂μ) = 1 - a*t +
      ∫ v, (∫ s, capSpeed (state s v) ∂μ) ∂ν := by
    calc
      _ = ∫ s, 1 - jump s + (∫ v, capSpeed (state s v) ∂ν) ∂μ :=
        integral_congr_ae heq
      _ = (∫ s, (1:ℝ) - jump s ∂μ) +
          (∫ s, (∫ v, capSpeed (state s v) ∂ν) ∂μ) := by
        have hA : Integrable (fun s : Ω => (1:ℝ) - jump s) μ :=
          (integrable_const (1:ℝ)).sub hj
        have hB : Integrable (fun s => ∫ v, capSpeed (state s v) ∂ν) μ :=
          hk.integral_prod_left
        exact integral_add hA hB
      _ = _ := by
        have hd := integral_sub (integrable_const (1:ℝ)) hj
        have hs : (∫ s, (1:ℝ)-jump s ∂μ) = 1 - a*t := by
          simpa [hjump] using hd
        rw [hs]
        congr 1
        exact integral_integral_swap (f := fun s v => capSpeed (state s v)) hk
  rw [heq']
  apply add_le_add_right
  apply integral_mono_ae hk.integral_prod_right hmean
  have H := hk.prod_left_ae
  filter_upwards [hstate,H] with v hv hkv
  exact averaged_cap_speed hv.1 hv.2 hkv

end ConversePlank

/-! ## CapPath -/
open Set MeasureTheory Real
open scoped ENNReal
namespace ConversePlank

noncomputable def pathState : List (ℝ × ℝ) → ℝ → ℝ → ℝ
  | [], c, t => capFlow c t
  | (h,w)::es, c, t =>
    if t < h then capFlow c t else pathState es (capFlow c h-w) (t-h)

noncomputable def widthBefore : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (h,w)::es, t => if t < h then 0 else w + widthBefore es (t-h)

def pathSafe : List (ℝ × ℝ) → ℝ → ℝ → Prop
  | [], c, _ => -1 ≤ c ∧ c ≤ 1
  | (h,w)::es, c,t =>
    (-1 ≤ c ∧ c ≤ 1) ∧ 0 ≤ h ∧ (h ≤ t → pathSafe es (capFlow c h-w) (t-h))

theorem measurable_capFlow {Ω : Type*} [MeasurableSpace Ω] {c t : Ω → ℝ}
    (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun s => capFlow (c s) (t s)) :=
  continuous_cos.measurable.comp (((continuous_arccos.measurable.comp hc).sub ht).max measurable_const)

theorem measurable_pathState {Ω : Type*} [MeasurableSpace Ω] (es : List ((Ω → ℝ) × (Ω → ℝ)))
    (hs : ∀ e ∈ es, Measurable e.1 ∧ Measurable e.2)
    {c t : Ω → ℝ} (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun s => pathState (es.map (fun e => (e.1 s,e.2 s))) (c s) (t s)) := by
  induction es generalizing c t with
  | nil => simpa [pathState] using measurable_capFlow hc ht
  | cons e es ih =>
    have he := hs e (List.mem_cons_self ..)
    simp only [List.map_cons, pathState]
    exact (measurable_capFlow hc ht).ite (measurableSet_lt ht he.1)
      (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
        ((measurable_capFlow hc he.1).sub he.2) (ht.sub he.1))

theorem measurable_pathState_fixed (es : List (ℝ × ℝ)) (c : ℝ) :
    Measurable (pathState es c) := by
  induction es generalizing c with
  | nil => simpa [pathState] using (measurable_capFlow (c:=fun _ : ℝ => c) measurable_const measurable_id)
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    simpa only [pathState, id, Pi.sub_apply, Function.comp_apply] using
      (measurable_capFlow (c:=fun _ : ℝ => c) measurable_const measurable_id).ite
        (measurableSet_lt measurable_id (measurable_const (a:=h)))
        ((ih (capFlow c h-w)).comp (measurable_id.sub measurable_const))

theorem intervalIntegrable_pathSpeed (es : List (ℝ × ℝ)) (c a b : ℝ) :
    IntervalIntegrable (fun t => capSpeed (pathState es c t)) volume a b := by
  have hm := continuous_sqrt.measurable.comp ((measurable_const.sub ((measurable_pathState_fixed es c).pow_const 2)) :
    Measurable (fun x => 1-pathState es c x ^ 2))
  refine ⟨?_,?_⟩ <;> apply (integrableOn_const (C:=(1:ℝ)) measure_Ioc_lt_top.ne).mono' hm.aestronglyMeasurable <;>
    filter_upwards with x <;>
    change |√(1 - pathState es c x ^ 2)| ≤ 1 <;>
    rw [abs_of_nonneg (sqrt_nonneg _)] <;>
    exact sqrt_le_one.mpr (by nlinarith only [sq_nonneg (pathState es c x)])

theorem path_flow_and_jumps (es : List (ℝ × ℝ)) (c t : ℝ)
    (ht : 0 ≤ t) (hs : pathSafe es c t) :
    pathState es c t = c - widthBefore es t +
      ∫ v in (0:ℝ)..t, capSpeed (pathState es c v) := by
  induction es generalizing c t with
  | nil =>
    simp only [pathState, widthBefore, sub_zero]
    rw [show (∫ v in (0:ℝ)..t, capSpeed (capFlow c v)) = capFlow c t - c from
      capFlow_variation c t hs.1 hs.2 ht]
    ring
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    obtain ⟨hc,hh,hs'⟩ := hs
    by_cases hlt : t < h
    · have hI : (∫ v in (0:ℝ)..t, capSpeed (pathState ((h,w)::es) c v))
        = ∫ v in (0:ℝ)..t, capSpeed (capFlow c v) := by
        apply intervalIntegral.integral_congr_Ioo_of_le ht
        intro v hv
        simp [pathState, hv.2.trans hlt]
      rw [hI]
      simp only [pathState, widthBefore, hlt, if_true, sub_zero]
      rw [show (∫ v in (0:ℝ)..t, capSpeed (capFlow c v)) = capFlow c t - c from
        capFlow_variation c t hc.1 hc.2 ht]
      ring
    · have hge : h ≤ t := le_of_not_gt hlt
      have hI₀ : (∫ v in (0:ℝ)..h, capSpeed (pathState ((h,w)::es) c v)) = capFlow c h - c := by
        rw [← capFlow_variation c h hc.1 hc.2 hh]
        apply intervalIntegral.integral_congr_Ioo_of_le hh
        intro v hv
        simp [pathState, hv.2, capSpeed]
      have hI₁ : (∫ v in h..t, capSpeed (pathState ((h,w)::es) c v))
        = ∫ v in (0:ℝ)..(t-h), capSpeed (pathState es (capFlow c h-w) v) := by
        calc
          _ = ∫ v in h..t, capSpeed (pathState es (capFlow c h-w) (v-h)) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hge
            intro v hv
            simp [pathState, not_lt_of_ge hv.1.le]
          _ = _ := by
            simpa only [sub_self] using
              (intervalIntegral.integral_comp_sub_right
                (f:=fun v => capSpeed (pathState es (capFlow c h-w) v)) (a:=h) (b:=t) h)
      have hI := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pathSpeed ((h,w)::es) c 0 h)
        (intervalIntegrable_pathSpeed ((h,w)::es) c h t)
      rw [← hI, hI₀, hI₁]
      simp only [pathState, widthBefore, hlt, if_false]
      rw [ih _ _ (sub_nonneg.mpr hge) (hs' hge)]
      ring

end ConversePlank

/-! ## CapPhaseProbability -/
open Set MeasureTheory Real
open scoped ENNReal BigOperators
namespace ConversePlank

noncomputable def phaseMeasure (P : ℝ) : Measure ℝ :=
  (ENNReal.ofReal P)⁻¹ • volume.restrict (Ioc 0 P)

theorem phaseMeasure_probability {P : ℝ} (hP : 0 < P) : IsProbabilityMeasure (phaseMeasure P) := by
  constructor
  rw [phaseMeasure, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [hP]) ENNReal.ofReal_ne_top

theorem expected_jump_width {ι : Type*} (I : Finset ι) {P t : ℝ}
    (hP : 0 < P) (θ w : ι → ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (ht₀ : 0 ≤ t) (htP : t ≤ P) :
    (∫ s : ℝ, ∑ i ∈ I, (phaseHits P (θ i) t).indicator (fun _ => w i) s
      ∂phaseMeasure P) = (∑ i ∈ I, w i) / P * t := by
  let ν := volume.restrict (Ioc (0:ℝ) P)
  have hm (i : ι) : MeasurableSet (phaseHits P (θ i) t) :=
    measurableSet_Ioc.union measurableSet_Ioc
  have hint : ∀ i ∈ I, Integrable ((phaseHits P (θ i) t).indicator (fun _ => w i)) ν := by
    intro i hi
    rw [integrable_indicator_iff (hm i)]
    apply integrableOn_const (hC := by simp)
  have H : (∫ s : ℝ, ∑ i ∈ I, (phaseHits P (θ i) t).indicator (fun _ => w i) s ∂ν)
      = t * ∑ i ∈ I, w i := by
    rw [integral_finsetSum I hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have he : ν.real (phaseHits P (θ i) t) = t := by
      dsimp [ν]
      rw [measureReal_restrict_apply (hm i),
        inter_eq_left.mpr (phaseHits_subset (hθ₀ i hi) (hθP i hi) htP)]
      exact phaseHits_measure (hθ₀ i hi) ht₀ htP
    rw [integral_indicator_const _ (hm i), he, smul_eq_mul]
  rw [phaseMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hP.le]
  change P⁻¹ * (∫ s : ℝ, ∑ i ∈ I, (phaseHits P (θ i) t).indicator (fun _ => w i) s ∂ν) = _
  rw [H]
  ring

end ConversePlank

/-! ## CapEventTimes -/
open Set MeasureTheory Real
namespace ConversePlank

def absoluteTimes : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (h,w)::es => (h,w) :: (absoluteTimes es).map (fun e => (h+e.1,e.2))

noncomputable def countedWidths (t : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (s,w)::es => (if s ≤ t then w else 0) + countedWidths t es

theorem absoluteTimes_nonneg (es : List (ℝ × ℝ)) (hs : ∀ e ∈ es, 0 ≤ e.1) :
    ∀ x ∈ absoluteTimes es, 0 ≤ x.1 := by
  induction es with
  | nil => simp [absoluteTimes]
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    have hh := hs (h,w) (List.mem_cons_self ..)
    have htail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    intro x hx
    simp only [absoluteTimes, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨z,hz,rfl⟩
    · exact hh
    · exact add_nonneg hh (htail z hz)

theorem countedWidths_shift (es : List (ℝ × ℝ)) (h t : ℝ) :
    countedWidths t (es.map (fun e => (h+e.1,e.2))) = countedWidths (t-h) es := by
  induction es with
  | nil => simp [countedWidths]
  | cons e es ih =>
    obtain ⟨u,w⟩ := e
    simp only [List.map_cons, countedWidths, ih]
    congr 1
    congr 1
    apply propext
    constructor <;> intro H <;> linarith

theorem countedWidths_before_all (es : List (ℝ × ℝ)) (t : ℝ) (ht : ∀ e ∈ es, t < e.1) :
    countedWidths t es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    have hh := ht (h,w) (List.mem_cons_self ..)
    rw [countedWidths, if_neg (not_le_of_gt hh), ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)), add_zero]

theorem widthBefore_agrees (es : List (ℝ × ℝ)) (hs : ∀ e ∈ es, 0 ≤ e.1) (t : ℝ) :
    widthBefore es t = countedWidths t (absoluteTimes es) := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    have htail (u : ℝ × ℝ) (hu : u ∈ es) := hs u (List.mem_cons_of_mem _ hu)
    simp only [widthBefore, absoluteTimes, countedWidths, countedWidths_shift]
    by_cases hlt : t < h
    · rw [if_pos hlt, if_neg (not_le_of_gt hlt)]
      exact (by
        rw [countedWidths_before_all _ _
          (fun x hx => lt_of_lt_of_le (sub_neg.mpr hlt) (absoluteTimes_nonneg es htail x hx)),
          add_zero])
    · rw [if_neg hlt, if_pos (le_of_not_gt hlt), ih htail]

end ConversePlank

/-! ## CapLift -/
open Set MeasureTheory Real
open scoped ENNReal BigOperators
namespace ConversePlank

noncomputable def visitTime (P θ s : ℝ) : ℝ :=
  if s ≤ θ then θ-s else θ+P-s

theorem measurable_visitTime (P θ : ℝ) : Measurable (visitTime P θ) := by
  exact (measurable_const.sub measurable_id).ite measurableSet_Iic
    (measurable_const.sub measurable_id)

theorem visitTime_range {P θ s : ℝ} (hθ₀ : 0 ≤ θ) (hθP : θ ≤ P) (hs : s ∈ Ioc 0 P) :
    visitTime P θ s ∈ Icc 0 P := by
  obtain ⟨hl,hr⟩ := hs
  unfold visitTime
  split_ifs with h
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem visit_eq_phaseHits {P θ s t : ℝ} (hθ₀ : 0 ≤ θ) (hθP : θ ≤ P)
    (htP : t ≤ P) (hs : s ∈ Ioc 0 P) (e₀ : s ≠ θ-t) (e₁ : s ≠ θ-t+P)
    (_e₂ : s ≠ θ) :
    visitTime P θ s ≤ t ↔ s ∈ phaseHits P θ t := by
  rw [phaseHits_lift hθ₀ hθP htP]
  simp only [mem_inter_iff, mem_union, hs, true_and, mem_Ioc]
  unfold visitTime
  obtain ⟨h0,hP⟩ := hs
  by_cases h : s ≤ θ
  · rw [if_pos h]
    constructor
    · intro H
      exact Or.inl ⟨lt_of_le_of_ne (by linarith) (Ne.symm e₀), h⟩
    · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩) <;> linarith
  · rw [if_neg h]
    constructor
    · intro H
      exact Or.inr ⟨lt_of_le_of_ne (by linarith) (Ne.symm e₁), by linarith⟩
    · rintro (⟨hl,hr⟩ | ⟨hl,hr⟩) <;> linarith

theorem ae_phase_support (P : ℝ) : ∀ᵐ s ∂phaseMeasure P, s ∈ Ioc 0 P := by
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

theorem ae_phase_ne (P y : ℝ) : ∀ᵐ s ∂phaseMeasure P, s ≠ y := by
  exact Measure.ae_smul_measure ((volume.ae_ne y).filter_mono (ae_mono Measure.restrict_le_self)) _

theorem lift_jump_expectation {ι : Type*} (I : Finset ι) {P t : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (ht₀ : 0 ≤ t) (htP : t ≤ P) :
    (∫ s : ℝ, ∑ i ∈ I, (if visitTime P (θ i) s ≤ t then w i else 0) ∂phaseMeasure P)
      = (∑ i ∈ I, w i) / P * t := by
  have H (i : I) : ∀ᵐ s ∂phaseMeasure P,
    (if visitTime P (θ i) s ≤ t then w i else 0)
      = (phaseHits P (θ i) t).indicator (fun _ => w i) s := by
    filter_upwards [ae_phase_support P, ae_phase_ne P (θ i-t), ae_phase_ne P (θ i-t+P),
      ae_phase_ne P (θ i)] with s hs h₀ h₁ h₂
    simp only [Set.indicator]
    have eq := visit_eq_phaseHits (hθ₀ i i.2) (hθP i i.2) htP hs h₀ h₁ h₂
    by_cases q : visitTime P (θ i) s ≤ t
    · simp [q, eq.mp q]
    · have hnot : s ∉ phaseHits P (θ i) t := fun e => q (eq.mpr e)
      simp [q, hnot]
  rw [← expected_jump_width I hP θ w hθ₀ hθP ht₀ htP]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.2 H] with s hs
  exact Finset.sum_congr rfl fun i hi => hs ⟨i,hi⟩

end ConversePlank

/-! ## CapSchedule -/
open Set MeasureTheory Real
namespace ConversePlank

def relativeTimes : ℝ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | _, [] => []
  | a, (t,w)::es => (t-a,w) :: relativeTimes t es

theorem absolute_relative (es : List (ℝ × ℝ)) (a : ℝ) :
    absoluteTimes (relativeTimes a es) = es.map (fun e => (e.1-a,e.2)) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t,w⟩ := e
    simp only [relativeTimes, absoluteTimes, List.map_cons, ih, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    ring

theorem relative_nonneg (es : List (ℝ × ℝ)) (a : ℝ)
    (hs : es.Pairwise (fun e f => e.1 ≤ f.1)) (h : ∀ e ∈ es, a ≤ e.1) :
    ∀ x ∈ relativeTimes a es, 0 ≤ x.1 := by
  induction es generalizing a with
  | nil => simp [relativeTimes]
  | cons e es ih =>
    obtain ⟨t,w⟩ := e
    obtain ⟨ht,hs⟩ := List.pairwise_cons.mp hs
    intro x hx
    rw [relativeTimes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact sub_nonneg.mpr (h (t,w) (List.mem_cons_self ..))
    · exact ih t hs ht x hx

theorem countedWidths_perm (t : ℝ) {a b : List (ℝ × ℝ)} (h : a.Perm b) :
    countedWidths t a = countedWidths t b := by
  induction h with
  | nil => rfl
  | cons x h ih => obtain ⟨_,_⟩ := x; simp only [countedWidths, ih]
  | swap x y es => obtain ⟨_,_⟩ := x; obtain ⟨_,_⟩ := y; simp only [countedWidths]; ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Sorting the visits leaves the width already spent unchanged. -/
theorem chronological_width {unsorted sorted : List (ℝ × ℝ)} (t : ℝ)
    (hp : sorted.Perm unsorted) (ho : sorted.Pairwise (fun e f => e.1 ≤ f.1))
    (h : ∀ e ∈ unsorted, 0 ≤ e.1) :
    widthBefore (relativeTimes 0 sorted) t = countedWidths t unsorted := by
  rw [widthBefore_agrees _ (relative_nonneg sorted 0 ho (fun e he => h e (hp.mem_iff.mp he))),
    absolute_relative]
  simpa [sub_zero, Prod.eta] using (countedWidths_perm t hp)

end ConversePlank

/-! ## CapChronology -/
open Set MeasureTheory Real
open scoped ENNReal BigOperators
namespace ConversePlank

noncomputable def orderedEvents (a : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  a.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem orderedEvents_sorted (a : List (ℝ × ℝ)) :
    (orderedEvents a).Pairwise (fun e f => e.1 ≤ f.1) := by
  unfold orderedEvents
  have H := List.pairwise_mergeSort
    (le := fun (e f : ℝ × ℝ) => decide (e.1 ≤ f.1))
    (fun e f g h₁ h₂ => decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
    (fun e f => by rcases le_total e.1 f.1 with h|h <;> simp [h]) a
  simpa only [decide_eq_true_eq] using H

theorem orderedEvents_perm (a : List (ℝ × ℝ)) :
    (orderedEvents a).Perm a := List.mergeSort_perm _ _

noncomputable def visits {ι : Type*} (I : Finset ι) (P : ℝ) (θ w : ι → ℝ) (s : ℝ) :
    List (ℝ × ℝ) := I.toList.map (fun i => (visitTime P (θ i) s,w i))

noncomputable def chronologicalGaps {ι : Type*} (I : Finset ι) (P : ℝ) (θ w : ι → ℝ) (s : ℝ) :
    List (ℝ × ℝ) := relativeTimes 0 (orderedEvents (visits I P θ w s))

theorem countedWidths_visits {ι : Type*} (I : Finset ι) (P t s : ℝ) (θ w : ι → ℝ) :
    countedWidths t (visits I P θ w s)
      = ∑ i ∈ I, (if visitTime P (θ i) s ≤ t then w i else 0) := by
  unfold visits
  let f := fun i => if visitTime P (θ i) s ≤ t then w i else 0
  have H : ∀ l : List ι, countedWidths t (l.map (fun i => (visitTime P (θ i) s,w i))) = (l.map f).sum := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, countedWidths, ih, List.sum_cons, f]
  rw [H]
  change ((I.val.toList).map f).sum = _
  rw [Multiset.sum_map_toList]
  rfl

theorem width_chronologicalGaps {ι : Type*} (I : Finset ι) (P t s : ℝ) (θ w : ι → ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P) (hs : s ∈ Ioc 0 P) :
    widthBefore (chronologicalGaps I P θ w s) t
      = ∑ i ∈ I, (if visitTime P (θ i) s ≤ t then w i else 0) := by
  rw [← countedWidths_visits I P t s θ w]
  apply chronological_width _ (orderedEvents_perm _) (orderedEvents_sorted _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have hI : i ∈ I := Finset.mem_toList.mp hi
  exact (visitTime_range (hθ₀ i hI) (hθP i hI) hs).1

theorem expected_scheduled_width {ι : Type*} (I : Finset ι) {P t : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (ht₀ : 0 ≤ t) (htP : t ≤ P) :
    (∫ s : ℝ, widthBefore (chronologicalGaps I P θ w s) t ∂phaseMeasure P)
      = (∑ i ∈ I, w i) / P * t := by
  rw [← lift_jump_expectation I hP θ w hθ₀ hθP ht₀ htP]
  apply integral_congr_ae
  filter_upwards [ae_phase_support P] with s hs
  exact width_chronologicalGaps I P t s θ w hθ₀ hθP hs

end ConversePlank

/-! ## CapMeasurability -/
open Set MeasureTheory Real
namespace ConversePlank

noncomputable def phaseCell {ι : Type*} (I M : Finset ι) (θ : ι → ℝ) : Set ℝ := by
  classical
  exact ⋂ i : I, if (i : ι) ∈ M then Ioi (θ i) else Iic (θ i)

theorem measurable_phaseCell {ι : Type*} (I M : Finset ι) (θ : ι → ℝ) :
    MeasurableSet (phaseCell I M θ) := by
  classical
  unfold phaseCell
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

noncomputable def shiftedSchedule {ι : Type*} (I M : Finset ι) (P : ℝ) (θ w : ι → ℝ) :
    List (ℝ × ℝ) := by
  classical
  exact orderedEvents (I.toList.map (fun i => (θ i + (if i ∈ M then P else 0), w i)))

theorem orderedVisits_on_cell {ι : Type*} (I M : Finset ι) (P : ℝ) (θ w : ι → ℝ) {s : ℝ}
    (hs : s ∈ phaseCell I M θ) :
    orderedEvents (visits I P θ w s) =
      (shiftedSchedule I M P θ w).map (fun e => (e.1-s,e.2)) := by
  classical
  unfold shiftedSchedule orderedEvents
  rw [List.map_mergeSort (s := fun (e f : ℝ × ℝ) => decide (e.1 ≤ f.1))
    (by intro a _ b _; simp)]
  congr 1
  unfold visits
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold phaseCell at hs
  have H := mem_iInter.mp hs ⟨i, Finset.mem_toList.mp hi⟩
  by_cases hm : i ∈ M
  · have H' : θ i < s := by simpa [hm] using H
    simp [visitTime, hm, not_le.mpr H']
  · have H' : s ≤ θ i := by simpa [hm] using H
    simp [visitTime, hm, H']

theorem measurable_path_absolute {Ω : Type*} [MeasurableSpace Ω] (es : List ((Ω → ℝ) × (Ω → ℝ)))
    (hs : ∀ e ∈ es, Measurable e.1 ∧ Measurable e.2)
    {a c t : Ω → ℝ} (ha : Measurable a) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun s => pathState (relativeTimes (a s) (es.map (fun e => (e.1 s,e.2 s)))) (c s) (t s)) := by
  induction es generalizing a c t with
  | nil => simpa [relativeTimes,pathState] using measurable_capFlow hc ht
  | cons e es ih =>
    have he := hs e (List.mem_cons_self ..)
    have hh := he.1.sub ha
    simp only [List.map_cons, relativeTimes, pathState]
    exact (measurable_capFlow hc ht).ite (measurableSet_lt ht hh)
      (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)) he.1
        ((measurable_capFlow hc hh).sub he.2) (ht.sub hh))

theorem measurable_shifted_state (es : List (ℝ × ℝ)) :
    Measurable (fun p : ℝ × ℝ =>
      pathState (relativeTimes 0 (es.map (fun e => (e.1-p.1,e.2)))) 1 p.2) := by
  let f : ℝ × ℝ → ((ℝ × ℝ) → ℝ) × ((ℝ × ℝ) → ℝ) :=
    fun e => (fun p => e.1-p.1, fun _ => e.2)
  have hf : ∀ e ∈ es.map f, Measurable e.1 ∧ Measurable e.2 := by
    intro e he
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    exact ⟨measurable_const.sub measurable_fst, measurable_const⟩
  simpa only [List.map_map,Function.comp_def,f] using
    (measurable_path_absolute (es.map f) hf (a := fun _ => 0) (c := fun _ => 1)
      measurable_const measurable_const measurable_snd)

theorem measurable_chronological_state {ι : Type*} (I : Finset ι) (P : ℝ) (θ w : ι → ℝ) :
    Measurable (fun p : ℝ × ℝ => pathState (chronologicalGaps I P θ w p.1) 1 p.2) := by
  classical
  intro B hB
  let f := fun M : I.powerset => (Prod.fst ⁻¹' phaseCell I M θ) ∩
    ((fun p : ℝ × ℝ => pathState
      (relativeTimes 0 ((shiftedSchedule I M P θ w).map (fun e => (e.1-p.1,e.2)))) 1 p.2) ⁻¹' B)
  have H : (fun p : ℝ × ℝ => pathState (chronologicalGaps I P θ w p.1) 1 p.2) ⁻¹' B =
      ⋃ M, f M := by
    ext p
    simp only [mem_preimage,mem_iUnion,f, mem_inter_iff]
    constructor
    · intro hp
      let M := I.filter (fun i => θ i < p.1)
      have hM : M ∈ I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hs : p.1 ∈ phaseCell I M θ := by
        unfold phaseCell
        apply mem_iInter.mpr
        intro i
        simp only [M,Finset.mem_filter,i.2,true_and]
        by_cases hl : θ i < p.1
        · simpa [hl] using hl
        · simpa [hl] using (le_of_not_gt hl)
      refine ⟨⟨M,hM⟩,hs,?_⟩
      simpa only [chronologicalGaps, orderedVisits_on_cell I M P θ w hs] using hp
    · rintro ⟨M,hM,h⟩
      simpa only [chronologicalGaps, orderedVisits_on_cell I M P θ w hM] using h
  rw [H]
  apply MeasurableSet.iUnion
  intro M
  exact (measurable_fst (measurable_phaseCell I M θ)).inter
    (measurable_shifted_state (shiftedSchedule I M P θ w) hB)

end ConversePlank

/-! ## CapActualAverage -/
open Set MeasureTheory Real
open scoped ENNReal BigOperators
namespace ConversePlank

theorem pathState_range (es : List (ℝ × ℝ)) (c t : ℝ) :
    pathState es c t ∈ Icc (-1:ℝ) 1 := by
  induction es generalizing c t with
  | nil => exact ⟨neg_one_le_cos _, cos_le_one _⟩
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    unfold pathState
    split_ifs
    · exact ⟨neg_one_le_cos _, cos_le_one _⟩
    · exact ih _ _

theorem integrable_bounded_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using h x))

theorem abs_capSpeed_le (c : ℝ) : |capSpeed c| ≤ 1 := by
  change |√(1 - c ^ 2)| ≤ 1
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact sqrt_le_one.mpr (by nlinarith only [sq_nonneg c])

theorem measurable_capSpeed : Measurable capSpeed :=
  continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))

theorem actual_average_sweep {ι : Type*} (I : Finset ι) {P t : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (ht₀ : 0 ≤ t) (htP : t ≤ P)
    (hs : ∀ s ∈ Ioc 0 P, pathSafe (chronologicalGaps I P θ w s) 1 t) :
    let m := fun v => ∫ s, pathState (chronologicalGaps I P θ w s) 1 v ∂phaseMeasure P
    let k := fun v => ∫ s, capSpeed (pathState (chronologicalGaps I P θ w s) 1 v) ∂phaseMeasure P
    (m t = 1 - ((∑ i ∈ I, w i) / P)*t + ∫ v in Ioc 0 t, k v) ∧
      m t ≤ 1 - ((∑ i ∈ I, w i) / P)*t + ∫ v in Ioc 0 t, capSpeed (m v) := by
  let μ := phaseMeasure P
  let ν := volume.restrict (Ioc (0:ℝ) t)
  letI : IsProbabilityMeasure μ := phaseMeasure_probability hP
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using (measure_Ioc_lt_top (μ := volume) (a := (0:ℝ)) (b := t))⟩
  let state := fun s v => pathState (chronologicalGaps I P θ w s) 1 v
  let j := fun s => widthBefore (chronologicalGaps I P θ w s) t
  let W := fun s => ∑ i ∈ I, (if visitTime P (θ i) s ≤ t then w i else 0)
  have hM : Measurable (fun p : ℝ × ℝ => state p.1 p.2) :=
    measurable_chronological_state I P θ w
  have hint (v : ℝ) : Integrable (fun s => state s v) μ := by
    apply integrable_bounded_real (C := 1) (hM.comp (measurable_id.prodMk measurable_const))
    intro s
    exact abs_le.mpr (pathState_range _ _ _)
  have hj : Integrable j μ := by
    have H (i : ι) : Integrable (fun s => if visitTime P (θ i) s ≤ t then w i else 0) μ := by
      apply integrable_bounded_real (C := |w i|)
        (measurable_const.ite (measurableSet_le (measurable_visitTime P (θ i)) measurable_const)
          measurable_const)
      intro s
      split_ifs <;> simp
    have hw : Integrable W μ := integrable_finsetSum I (fun i _ => H i)
    apply hw.congr
    filter_upwards [ae_phase_support P] with s hsp
    exact (width_chronologicalGaps I P t s θ w hθ₀ hθP hsp).symm
  have hk : Integrable (fun p : ℝ × ℝ => capSpeed (state p.1 p.2)) (μ.prod ν) :=
    integrable_bounded_real (measurable_capSpeed.comp hM) (fun _ => abs_capSpeed_le _)
  have heq : ∀ᵐ s ∂μ, state s t = 1 - j s + ∫ v in Ioc 0 t, capSpeed (state s v) := by
    filter_upwards [ae_phase_support P] with s hsp
    simpa only [state,j, intervalIntegral.integral_of_le ht₀] using
      path_flow_and_jumps _ 1 t ht₀ (hs s hsp)
  have hstate : ∀ᵐ v : ℝ ∂ν,
      (∀ᵐ s ∂μ, state s v ∈ Icc (-1:ℝ) 1) ∧ Integrable (fun s => state s v) μ :=
    Filter.Eventually.of_forall fun v => ⟨Filter.Eventually.of_forall fun _ => pathState_range _ _ _,hint v⟩
  have hm : Measurable (fun v => ∫ s, state s v ∂μ) :=
    (hM.stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
  have hmean : IntegrableOn (fun v => capSpeed (∫ s, state s v ∂μ)) (Ioc 0 t) :=
    integrable_bounded_real (measurable_capSpeed.comp hm) (fun _ => abs_capSpeed_le _)
  have hJ : (∫ s, j s ∂μ) = ((∑ i ∈ I, w i) / P)*t :=
    expected_scheduled_width I hP θ w hθ₀ hθP ht₀ htP
  refine ⟨?_, average_sweep_step ht₀ state j hj (hint t) hk heq hJ hstate hmean⟩
  change (∫ s, state s t ∂μ) = _ + ∫ v, (∫ s, capSpeed (state s v) ∂μ) ∂ν
  calc
    _ = ∫ s, (1-j s) + (∫ v, capSpeed (state s v) ∂ν) ∂μ := integral_congr_ae heq
    _ = (∫ s,(1-j s) ∂μ) + (∫ s, (∫ v, capSpeed (state s v) ∂ν) ∂μ) :=
      integral_add ((integrable_const (1:ℝ)).sub hj) hk.integral_prod_left
    _ = _ := by
      rw [integral_sub (integrable_const (1:ℝ)) hj, integral_const, probReal_univ, one_smul, hJ,
        integral_integral_swap (f:=fun s v => capSpeed (state s v)) hk]

end ConversePlank

/-! ## CapHitting -/
open Set MeasureTheory Real
namespace ConversePlank

theorem travel_time_le {T a : ℝ} (hT : 0 ≤ T) (m F : ℝ → ℝ)
    (hF : ∀ t ∈ Icc 0 T, HasDerivAt F ((capSpeed (m t)-a)⁻¹) (m t))
    (hpos : ∀ t ∈ Icc 0 T, capSpeed (m t) < a)
    (hac : AbsolutelyContinuousOnInterval (F ∘ m) 0 T)
    (h : ∀ᵐ t : ℝ, t ∈ Icc 0 T → ∃ d : ℝ,
           HasDerivAt m d t ∧ d ≤ capSpeed (m t)-a) :
    T ≤ F (m T) - F (m 0) := by
  have H : (fun _ : ℝ => (1:ℝ)) ≤ᵐ[volume.restrict (Icc 0 T)] deriv (F ∘ m) := by
    change ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 T), (1:ℝ) ≤ deriv (F ∘ m) t
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h] with t ht htI
    obtain ⟨d,hd,hle⟩ := ht htI
    have hc := (hF t htI).comp t hd
    rw [hc.deriv]
    have hn : capSpeed (m t)-a < 0 := sub_neg.mpr (hpos t htI)
    have hmul := mul_le_mul_of_nonpos_left hle (inv_nonpos.mpr hn.le)
    rwa [inv_mul_cancel₀ hn.ne] at hmul
  have hi := hac.intervalIntegrable_deriv
  have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 T := intervalIntegrable_const
  have hI := intervalIntegral.integral_mono_ae_restrict hT h1 hi H
  rw [hac.integral_deriv_eq_sub] at hI
  simpa using hI

end ConversePlank

/-! ## CapActualDerivative -/
open Set MeasureTheory Real
open scoped ENNReal BigOperators Topology
namespace ConversePlank

noncomputable def phaseStateMean {ι : Type*} (I : Finset ι) (P : ℝ) (θ w : ι → ℝ)
    (t : ℝ) : ℝ :=
  ∫ s, pathState (chronologicalGaps I P θ w s) 1 t ∂phaseMeasure P

noncomputable def phaseMeanSpeed {ι : Type*} (I : Finset ι) (P : ℝ) (θ w : ι → ℝ)
    (t : ℝ) : ℝ :=
  ∫ s, capSpeed (pathState (chronologicalGaps I P θ w s) 1 t) ∂phaseMeasure P

theorem actual_phase_differential {ι : Type*} (I : Finset ι) {P : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hs : ∀ t ∈ Icc 0 P, ∀ s ∈ Ioc 0 P, pathSafe (chronologicalGaps I P θ w s) 1 t) :
    let a := (∑ i ∈ I,w i)/P
    let m := phaseStateMean I P θ w
    m 0 = 1 ∧ AbsolutelyContinuousOnInterval m 0 P ∧
      ∀ᵐ t : ℝ, t ∈ Icc 0 P → ∃ d : ℝ,
        HasDerivAt m d t ∧ d ≤ capSpeed (m t)-a := by
  let μ := phaseMeasure P
  letI : IsProbabilityMeasure μ := phaseMeasure_probability hP
  let m := phaseStateMean I P θ w
  let k := phaseMeanSpeed I P θ w
  let a := (∑ i ∈ I,w i)/P
  let f := fun t => 1-a*t + ∫ v in (0:ℝ)..t, k v
  have E : EqOn m f (Icc 0 P) := by
    intro t ht
    simpa only [m,f,k,a,phaseStateMean,phaseMeanSpeed,intervalIntegral.integral_of_le ht.1] using
      (actual_average_sweep I hP θ w hθ₀ hθP ht.1 ht.2 (hs t ht)).1
  have hM := measurable_chronological_state I P θ w
  have hmk : Measurable k := by
    exact ((measurable_capSpeed.comp hM).stronglyMeasurable.integral_prod_left' (μ:=μ)).measurable
  have hk : ∀ v, |k v| ≤ 1 := by
    intro v
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_integral_le_integral_norm _) (by
      have hh := measurable_capSpeed.comp (hM.comp (measurable_id.prodMk
        (measurable_const (a:=v))))
      have hi := integrable_bounded_real (μ:=μ) hh (fun _ => abs_capSpeed_le _)
      calc
        (∫ s, ‖capSpeed (pathState (chronologicalGaps I P θ w s) 1 v)‖ ∂μ) ≤
            ∫ _s : ℝ, (1:ℝ) ∂μ :=
          integral_mono hi.norm (integrable_const _) (fun _ => abs_capSpeed_le _)
        _ = 1 := by simp)
  have ik : IntervalIntegrable k volume 0 P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le]
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) P)) := ⟨by simp⟩
    exact integrable_bounded_real hmk hk
  refine ⟨?_,?_,?_⟩
  · rw [show phaseStateMean I P θ w 0 = f 0 from E ⟨le_rfl,hP.le⟩]
    simp [f]
  · have hlin : AbsolutelyContinuousOnInterval (fun t : ℝ => 1-a*t) 0 P :=
      (show LipschitzWith ‖a‖₊ (fun t : ℝ => 1-a*t) from
        lipschitzWith_iff_dist_le_mul.mpr (fun x y => by
          simp only [Real.dist_eq, coe_nnnorm,Real.norm_eq_abs]
          rw [show 1-a*x-(1-a*y)=-(a*(x-y)) by ring, abs_neg, abs_mul])).lipschitzOnWith.absolutelyContinuousOnInterval
    have H := hlin.add (ik.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    rw [absolutelyContinuousOnInterval_iff] at H ⊢
    intro ε hε
    obtain ⟨δ,hδ, HH⟩ := H ε hε
    refine ⟨δ,hδ,fun L hL hlen => ?_⟩
    apply lt_of_eq_of_lt _ (HH L hL hlen)
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := hL.1 i hi
    rw [uIcc_of_le hP.le] at hi'
    change dist (m (L.2 i).1) (m (L.2 i).2) = dist (f (L.2 i).1) (f (L.2 i).2)
    rw [E hi'.1, E hi'.2]
  · have hzero : (0:ℝ) ∈ uIcc 0 P := left_mem_uIcc
    have hj (v : ℝ) : k v ≤ capSpeed (m v) := by
      have hm := hM.comp (measurable_id.prodMk (measurable_const (a:=v)))
      have hc : ∀ᵐ s ∂μ, pathState (chronologicalGaps I P θ w s) 1 v ∈ Icc (-1:ℝ) 1 :=
        Filter.Eventually.of_forall fun _ => pathState_range _ _ _
      exact averaged_cap_speed hc
        (integrable_bounded_real hm (fun _ => abs_le.mpr (pathState_range _ _ _)))
        (integrable_bounded_real (measurable_capSpeed.comp hm) (fun _ => abs_capSpeed_le _))
    filter_upwards [ik.ae_hasDerivAt_integral, volume.ae_ne (0:ℝ), volume.ae_ne P] with t ht ht0 htP htI
    have H := ht (by simpa only [uIcc_of_le hP.le] using htI) 0 hzero
    have hlin : HasDerivAt (fun t : ℝ => 1-a*t) (0-a) t :=
      (hasDerivAt_const t (1:ℝ)).sub (by simpa using (hasDerivAt_id t).const_mul a)
    have hf : HasDerivAt f (0-a+k t) t := hlin.add H
    have hE : m =ᶠ[𝓝 t] f := by
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne htI.1 ht0.symm) (lt_of_le_of_ne htI.2 htP)]
        with x hx using E ⟨hx.1.le,hx.2.le⟩
    exact ⟨_,hf.congr_of_eventuallyEq hE,by linarith [hj t]⟩

end ConversePlank

/-! ## FiniteSweep -/
open Real
namespace ConversePlank

noncomputable def proj (x y θ : ℝ) : ℝ := x*cos θ + y*sin θ
noncomputable def orth (x y θ : ℝ) : ℝ := -x*sin θ + y*cos θ

theorem rotated_proj_le (x y θ c h : ℝ) (hd : x^2+y^2 ≤ 1)
    (hz : proj x y θ ≤ c) (hh : 0 ≤ h) (hhπ : h ≤ π) :
    proj x y (θ+h) ≤ capFlow c h := by
  have hc : proj x y θ ^ 2 + orth x y θ ^ 2 = x^2+y^2 := by
    unfold proj orth
    nlinarith only [congrArg (fun z : ℝ => x^2*z) (sin_sq_add_cos_sq θ),
                    congrArg (fun z : ℝ => y^2*z) (sin_sq_add_cos_sq θ)]
  have he : proj x y (θ+h) = proj x y θ*cos h + orth x y θ*sin h := by
    unfold proj orth
    rw [cos_add, sin_add]
    ring
  rw [he]
  exact rotated_cap_support _ _ _ _ (hc.trans_le hd) hz hh hhπ

noncomputable def phase (gap : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => phase gap n + gap n

noncomputable def state (gap width : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => capFlow (state gap width n) (gap n) - width n

/-- If the finite cap sweep reaches -1, its translated strips cover all points of the disk. -/
theorem finite_sweep_cover (gap width : ℕ → ℝ) (n : ℕ)
    (hg : ∀ i < n, 0 ≤ gap i ∧ gap i ≤ π)
    (hs : state gap width n ≤ -1) (x y : ℝ) (hd : x^2+y^2 ≤ 1) :
    ∃ i < n, state gap width (i+1) ≤ proj x y (phase gap (i+1)) ∧
      proj x y (phase gap (i+1)) ≤ state gap width (i+1) + width i := by
  have h0 : proj x y (phase gap 0) ≤ state gap width 0 := by
    simp [proj, phase, state]
    nlinarith only [hd, sq_nonneg y]
  by_contra! h
  have step : ∀ i < n, proj x y (phase gap i) ≤ state gap width i →
      proj x y (phase gap (i+1)) < state gap width (i+1) := by
    intro i hi hu
    have hu' := rotated_proj_le x y (phase gap i) _ (gap i) hd hu
      (hg i hi).1 (hg i hi).2
    have hupper : proj x y (phase gap (i+1)) ≤ state gap width (i+1) + width i := by
      simp only [phase, state]
      linarith only [hu']
    exact lt_of_not_ge (fun hlo => (not_lt_of_ge hupper) (h i hi hlo))
  have every : ∀ i ≤ n, proj x y (phase gap i) ≤ state gap width i := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have hin : i < n := Nat.lt_of_succ_le hi
      exact (step i hin (ih hin.le)).le
  cases n with
  | zero => norm_num [state] at hs
  | succ k =>
    have hstrict := step k (Nat.lt_succ_self k) (every k (Nat.le_succ k))
    have hunit : -1 ≤ proj x y (phase gap (k+1)) := by
      have hc : proj x y (phase gap (k+1)) ^ 2 + orth x y (phase gap (k+1)) ^ 2 = x^2+y^2 := by
        unfold proj orth
        nlinarith only [congrArg (fun z : ℝ => x^2*z) (sin_sq_add_cos_sq (phase gap (k+1))),
                        congrArg (fun z : ℝ => y^2*z) (sin_sq_add_cos_sq (phase gap (k+1)))]
      nlinarith only [hd, hc, sq_nonneg (orth x y (phase gap (k+1)))]
    linarith only [hstrict, hunit, hs]

end ConversePlank

/-! ## CapGeometryBridge -/
open Set MeasureTheory Real
namespace ConversePlank

noncomputable def missesSweep : List (ℝ × ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | [], _, _, _, _ => True
  | (h,w)::es, c, θ, x, y =>
      let u := capFlow c h
      (proj x y (θ+h) ∉ Icc (u-w) u) ∧ missesSweep es (u-w) (θ+h) x y

theorem proj_unit_range (x y θ : ℝ) (hd : x^2+y^2 ≤ 1) :
    proj x y θ ∈ Icc (-1:ℝ) 1 := by
  have H : proj x y θ ^ 2 + orth x y θ ^ 2 = x^2+y^2 := by
    unfold proj orth
    nlinarith only [congrArg (fun z : ℝ => x^2*z) (sin_sq_add_cos_sq θ),
                    congrArg (fun z : ℝ => y^2*z) (sin_sq_add_cos_sq θ)]
  exact ⟨by nlinarith only [H,hd,sq_nonneg (orth x y θ)],
    by nlinarith only [H,hd,sq_nonneg (orth x y θ)]⟩

theorem sweep_miss_implies_safe (es : List (ℝ × ℝ))
    (hs : ∀ e ∈ es, 0 ≤ e.1 ∧ e.1 ≤ π ∧ 0 ≤ e.2)
    (x y : ℝ) (hd : x^2+y^2 ≤ 1) (c θ t : ℝ)
    (hc : c ≤ 1) (hx : proj x y θ ≤ c) (hm : missesSweep es c θ x y) :
    pathSafe es c t := by
  have hc' : -1 ≤ c := (proj_unit_range x y θ hd).1.trans hx
  induction es generalizing c θ t with
  | nil => exact ⟨hc',hc⟩
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    have H := hs (h,w) (List.mem_cons_self ..)
    have U := rotated_proj_le x y θ c h hd hx H.1 H.2.1
    have hg : proj x y (θ+h) < capFlow c h - w :=
      lt_of_not_ge (fun hp => hm.1 ⟨hp,U⟩)
    exact ⟨⟨hc',hc⟩,H.1,fun _ => ih
      (fun z hz => hs z (List.mem_cons_of_mem _ hz)) _ _ _
      (by unfold capFlow; linarith only [cos_le_one (max (arccos c-h) 0),H.2.2])
      hg.le hm.2 ((proj_unit_range x y (θ+h) hd).1.trans hg.le)⟩

theorem relative_at_most (es : List (ℝ × ℝ)) (a P : ℝ) (ha : 0 ≤ a)
    (h : ∀ e ∈ es, 0 ≤ e.1 ∧ e.1 ≤ P) :
    ∀ x ∈ relativeTimes a es, x.1 ≤ P := by
  induction es generalizing a with
  | nil => simp [relativeTimes]
  | cons e es ih =>
    obtain ⟨t,w⟩ := e
    have H := h (t,w) (List.mem_cons_self ..)
    intro x hx
    rw [relativeTimes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · change t-a ≤ P
      linarith only [H.2,ha]
    · exact ih t H.1 (fun e he => h e (List.mem_cons_of_mem _ he)) x hx

theorem actual_missed_implies_all_safe {ι : Type*} (I : Finset ι) {P : ℝ} (hP : P ≤ π)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hMiss : ∀ s ∈ Ioc 0 P, ∃ x y : ℝ, x^2+y^2 ≤ 1 ∧
      missesSweep (chronologicalGaps I P θ w s) 1 s x y) :
    ∀ t : ℝ, ∀ s ∈ Ioc 0 P, pathSafe (chronologicalGaps I P θ w s) 1 t := by
  intro t s hs
  obtain ⟨x,y,hxy,hm⟩ := hMiss s hs
  have H (e : ℝ × ℝ) (he : e ∈ orderedEvents (visits I P θ w s)) :
      (0 ≤ e.1 ∧ e.1 ≤ P) ∧ 0 ≤ e.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((orderedEvents_perm _).mem_iff.mp he)
    have hI := Finset.mem_toList.mp hi
    exact ⟨visitTime_range (hθ₀ i hI) (hθP i hI) hs,hw i hI⟩
  apply sweep_miss_implies_safe _ _ x y hxy 1 s t le_rfl (proj_unit_range x y s hxy).2 hm
  intro e he
  refine ⟨relative_nonneg _ 0 (orderedEvents_sorted _) (fun u hu => (H u hu).1.1) e he,
    (relative_at_most _ 0 P le_rfl (fun u hu => (H u hu).1) e he).trans hP,?_⟩
  have hwrel : ∀ (es : List (ℝ × ℝ)) a,
    (∀ x ∈ es, 0 ≤ x.2) → ∀ e ∈ relativeTimes a es, 0 ≤ e.2 := by
    intro es
    induction es with
    | nil => simp [relativeTimes]
    | cons h es ih =>
      obtain ⟨hh,ww⟩ := h
      intro a H' x hx
      rw [relativeTimes,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact H' (hh,ww) (List.mem_cons_self ..)
      · exact ih hh (fun e he' => H' e (List.mem_cons_of_mem _ he')) x hx
  exact hwrel _ _ (fun u hu => (H u hu).2) e he

end ConversePlank

/-! ## CapTimeBound -/
open Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators
namespace ConversePlank

theorem ac_lipschitz_comp {f g : ℝ → ℝ} {a b : ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  have hc : 0 < (C:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,H⟩ := hg (ε/((C:ℝ)+1)) (div_pos hε hc)
  refine ⟨δ,hδ,fun E hE hlen => ?_⟩
  have h := H E hE hlen
  have hl := lipschitzWith_iff_dist_le_mul.mp hf
  have A : (∑ i ∈ Finset.range E.1, dist ((f ∘ g) (E.2 i).1) ((f ∘ g) (E.2 i).2))
      ≤ (C:ℝ) * (∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hl _ _
  have B := (lt_div_iff₀ hc).mp h
  have NN : 0 ≤ ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := Finset.sum_nonneg fun _ _ => dist_nonneg
  linarith only [A,B,NN]

noncomputable def capTime (a x : ℝ) : ℝ := (capSpeed x-a)⁻¹

theorem capTime_continuous {a : ℝ} (ha : 1 < a) : Continuous (capTime a) := by
  have h : Continuous capSpeed := continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  exact (h.sub continuous_const).inv₀ (fun x => (sub_neg.mpr ((le_abs_self _).trans_lt ((abs_capSpeed_le x).trans_lt ha))).ne)

theorem capTime_nonpos {a : ℝ} (ha : 1 < a) (x : ℝ) : capTime a x ≤ 0 :=
  inv_nonpos.mpr (sub_nonpos.mpr ((le_abs_self _).trans ((abs_capSpeed_le x).trans ha.le)))

theorem capTime_abs {a : ℝ} (ha : 1 < a) (x : ℝ) : |capTime a x| ≤ (a-1)⁻¹ := by
  unfold capTime
  rw [abs_inv, abs_of_neg (sub_neg.mpr ((le_abs_self _).trans_lt ((abs_capSpeed_le x).trans_lt ha)))]
  exact inv_anti₀ (sub_pos.mpr ha) (by linarith only [(le_abs_self _).trans (abs_capSpeed_le x)])

theorem mean_mem {ι : Type*} (I : Finset ι) {P : ℝ} (hP : 0 < P) (θ w : ι → ℝ) (t : ℝ) :
    phaseStateMean I P θ w t ∈ Icc (-1:ℝ) 1 := by
  let μ := phaseMeasure P
  letI : IsProbabilityMeasure μ := phaseMeasure_probability hP
  let f := fun s => pathState (chronologicalGaps I P θ w s) 1 t
  have hme : Measurable f := (measurable_chronological_state I P θ w).comp
    (measurable_id.prodMk measurable_const)
  have HI := integrable_bounded_real (μ:=μ) hme (fun _ => abs_le.mpr (pathState_range _ _ _))
  constructor
  · have H := integral_mono (integrable_const (-1:ℝ) (μ:=μ)) HI (fun x => (pathState_range _ _ _).1)
    simpa [f,phaseStateMean,μ] using H
  · have H := integral_mono HI (integrable_const (1:ℝ) (μ:=μ)) (fun x => (pathState_range _ _ _).2)
    simpa [f,phaseStateMean,μ] using H

theorem failed_sweep_time_bound {ι : Type*} (I : Finset ι) {P : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hs : ∀ t ∈ Icc 0 P, ∀ s ∈ Ioc 0 P, pathSafe (chronologicalGaps I P θ w s) 1 t)
    (ha : 1 < (∑ i ∈ I,w i)/P) :
    P ≤ ∫ x in (-1:ℝ)..1, ((∑ i ∈ I,w i)/P-capSpeed x)⁻¹ := by
  let a := (∑ i ∈ I,w i)/P
  let m := phaseStateMean I P θ w
  let F := fun x => ∫ v in (1:ℝ)..x, capTime a v
  obtain ⟨h0,hac,hd⟩ := actual_phase_differential I hP θ w hθ₀ hθP hs
  have hF (x : ℝ) : HasDerivAt F (capTime a x) x :=
    ((capTime_continuous ha).integral_hasStrictDerivAt 1 x).hasDerivAt
  have hL : LipschitzWith (Real.toNNReal ((a-1)⁻¹)) F := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hF x).differentiableAt)
    intro x
    rw [(hF x).deriv]
    change (‖capTime a x‖₊ : ℝ) ≤ ↑(Real.toNNReal ((a-1)⁻¹))
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sub_nonneg.mpr ha.le))]
    exact capTime_abs ha x
  have HP : P ≤ F (m P)-F (m 0) :=
    travel_time_le hP.le m F (fun t _ => hF (m t))
      (fun t _ => (le_abs_self _).trans_lt ((abs_capSpeed_le (m t)).trans_lt ha))
      (ac_lipschitz_comp hL hac) hd
  rw [show m 0 = 1 from h0, show F 1 = 0 by simp [F], sub_zero] at HP
  have Hm := mean_mem I hP θ w P
  have hsub : F (m P) - F (-1) = ∫ x in (-1:ℝ)..m P, capTime a x :=
    intervalIntegral.integral_interval_sub_left
      ((capTime_continuous ha).intervalIntegrable _ _)
      ((capTime_continuous ha).intervalIntegrable _ _)
  have hnon : (∫ x in (-1:ℝ)..m P, capTime a x) ≤ 0 :=
    by rw [intervalIntegral.integral_of_le Hm.1]; exact integral_nonpos (fun _ => capTime_nonpos ha _)
  have hmax : F (m P) ≤ F (-1) := by linarith only [hsub,hnon]
  refine HP.trans (hmax.trans_eq ?_)
  change (∫ x in (1:ℝ)..(-1), capTime a x) = _
  rw [intervalIntegral.integral_symm (-1:ℝ) 1]
  rw [← intervalIntegral.integral_neg]
  simp only [capTime, neg_inv, neg_sub]
  rfl

/-- Every cyclic order of the given normal angles defines a legitimate placement.
If no such placement covers the disk, the period is bounded by the travel time. -/
theorem missed_geometry_time_bound {ι : Type*} (I : Finset ι) {P : ℝ} (hP : 0 < P) (hPπ : P ≤ π)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (hMiss : ∀ s ∈ Ioc 0 P, ∃ x y : ℝ, x^2+y^2 ≤ 1 ∧
       missesSweep (chronologicalGaps I P θ w s) 1 s x y)
    (ha : 1 < (∑ i ∈ I,w i)/P) :
    P ≤ ∫ x in (-1:ℝ)..1, ((∑ i ∈ I,w i)/P-capSpeed x)⁻¹ :=
  failed_sweep_time_bound I hP θ w hθ₀ hθP
    (fun t _ => actual_missed_implies_all_safe I hPπ θ w hθ₀ hθP hw hMiss t) ha

end ConversePlank

/-! ## CapStrict -/
open Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators
namespace ConversePlank

theorem capFlow_ge_start {c h : ℝ} (hc : c ∈ Icc (-1:ℝ) 1) (hh : 0 ≤ h) :
    c ≤ capFlow c h := by
  conv_lhs => rw [← cos_arccos hc.1 hc.2]
  apply cos_le_cos_of_nonneg_of_le_pi (le_max_right _ _) (arccos_le_pi c)
  exact max_le (sub_le_self _ hh) (arccos_nonneg _)

theorem missed_path_gt_neg_one (es : List (ℝ × ℝ))
    (hs : ∀ e ∈ es, 0 ≤ e.1 ∧ e.1 ≤ π ∧ 0 ≤ e.2)
    (x y : ℝ) (hd : x^2+y^2 ≤ 1) (c θ t : ℝ)
    (hc : -1 < c) (hc₁ : c ≤ 1) (hx : proj x y θ ≤ c)
    (hm : missesSweep es c θ x y) (ht : 0 ≤ t) :
    -1 < pathState es c t := by
  induction es generalizing c θ t with
  | nil => exact hc.trans_le (capFlow_ge_start ⟨hc.le,hc₁⟩ ht)
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    have H := hs (h,w) (List.mem_cons_self ..)
    have U := rotated_proj_le x y θ c h hd hx H.1 H.2.1
    have hg : proj x y (θ+h) < capFlow c h - w :=
      lt_of_not_ge (fun hp => hm.1 ⟨hp,U⟩)
    simp only [pathState]
    split_ifs with hlt
    · exact hc.trans_le (capFlow_ge_start ⟨hc.le,hc₁⟩ ht)
    · apply ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) _ _ _
        ((proj_unit_range x y (θ+h) hd).1.trans_lt hg) _ hg.le hm.2 (by linarith)
      unfold capFlow
      linarith only [cos_le_one (max (arccos c-h) 0),H.2.2]

theorem mean_gt_neg_one {ι : Type*} (I : Finset ι) {P t : ℝ} (hP : 0 < P) (θ w : ι → ℝ)
    (hp : ∀ᵐ s ∂phaseMeasure P, -1 < pathState (chronologicalGaps I P θ w s) 1 t) :
    -1 < phaseStateMean I P θ w t := by
  let μ := phaseMeasure P
  letI : IsProbabilityMeasure μ := phaseMeasure_probability hP
  let f := fun s => pathState (chronologicalGaps I P θ w s) 1 t
  have hme : Measurable f := (measurable_chronological_state I P θ w).comp
    (measurable_id.prodMk measurable_const)
  have HI := integrable_bounded_real (μ:=μ) hme (fun _ => abs_le.mpr (pathState_range _ _ _))
  have J := HI.add (integrable_const (1:ℝ))
  have H : (0:ℝ) < ∫ s, f s+1 ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ J).2 ?_
    · filter_upwards [hp] with s h using (by dsimp [f]; linarith : 0 ≤ f s + 1)
    · have hset : Function.support (fun s => f s+1) =ᵐ[μ] (univ : Set ℝ) := by
        filter_upwards [hp] with s hs
        change (f s + 1 ≠ 0) = True
        have h : 0 < f s+1 := by dsimp [f]; linarith
        exact propext (iff_true_intro h.ne')
      change 0 < μ (Function.support (fun s => f s+1))
      rw [measure_congr hset, measure_univ]
      simp
  rw [integral_add HI (integrable_const _), integral_const, probReal_univ, one_smul] at H
  change -1 < ∫ s, f s ∂μ
  linarith only [H]


theorem failed_sweep_strict_time_bound {ι : Type*} (I : Finset ι) {P : ℝ} (hP : 0 < P)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hs : ∀ t ∈ Icc 0 P, ∀ s ∈ Ioc 0 P, pathSafe (chronologicalGaps I P θ w s) 1 t)
    (hstrict : -1 < phaseStateMean I P θ w P)
    (ha : 1 < (∑ i ∈ I,w i)/P) :
    P < ∫ x in (-1:ℝ)..1, ((∑ i ∈ I,w i)/P-capSpeed x)⁻¹ := by
  let a := (∑ i ∈ I,w i)/P
  let m := phaseStateMean I P θ w
  let F := fun x => ∫ v in (1:ℝ)..x, capTime a v
  obtain ⟨h0,hac,hd⟩ := actual_phase_differential I hP θ w hθ₀ hθP hs
  have hF (x : ℝ) : HasDerivAt F (capTime a x) x :=
    ((capTime_continuous ha).integral_hasStrictDerivAt 1 x).hasDerivAt
  have hL : LipschitzWith (Real.toNNReal ((a-1)⁻¹)) F := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hF x).differentiableAt)
    intro x
    rw [(hF x).deriv]
    change (‖capTime a x‖₊ : ℝ) ≤ ↑(Real.toNNReal ((a-1)⁻¹))
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sub_nonneg.mpr ha.le))]
    exact capTime_abs ha x
  have HP : P ≤ F (m P)-F (m 0) :=
    travel_time_le hP.le m F (fun t _ => hF (m t))
      (fun t _ => (le_abs_self _).trans_lt ((abs_capSpeed_le (m t)).trans_lt ha))
      (ac_lipschitz_comp hL hac) hd
  rw [show m 0 = 1 from h0, show F 1 = 0 by simp [F], sub_zero] at HP
  have Hm := mean_mem I hP θ w P
  have hsub : F (m P) - F (-1) = ∫ x in (-1:ℝ)..m P, capTime a x :=
    intervalIntegral.integral_interval_sub_left
      ((capTime_continuous ha).intervalIntegrable _ _)
      ((capTime_continuous ha).intervalIntegrable _ _)
  have hnon : (∫ x in (-1:ℝ)..m P, capTime a x) < 0 := by
    have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (show (-1:ℝ) < m P from hstrict) (capTime_continuous ha).continuousOn
      (continuous_const (y:=(0:ℝ))).continuousOn (fun x _ => capTime_nonpos ha x)
      ⟨-1,⟨le_rfl,hstrict.le⟩, inv_lt_zero'.mpr (sub_neg.mpr
        ((le_abs_self _).trans_lt ((abs_capSpeed_le (-1)).trans_lt ha)))⟩
    simpa using H
  have hmax : F (m P) < F (-1) := by linarith only [hsub,hnon]
  refine (HP.trans_lt hmax).trans_eq ?_
  change (∫ x in (1:ℝ)..(-1), capTime a x) = _
  rw [intervalIntegral.integral_symm (-1:ℝ) 1]
  rw [← intervalIntegral.integral_neg]
  simp only [capTime, neg_inv, neg_sub]
  rfl


theorem chronological_gaps_admissible {ι : Type*} (I : Finset ι) {P : ℝ} (hP : P ≤ π)
    (θ w : ι → ℝ) (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hw : ∀ i ∈ I, 0 ≤ w i) {s : ℝ} (hs : s ∈ Ioc 0 P) :
    ∀ e ∈ chronologicalGaps I P θ w s, 0 ≤ e.1 ∧ e.1 ≤ π ∧ 0 ≤ e.2 := by
  have H (e : ℝ × ℝ) (he : e ∈ orderedEvents (visits I P θ w s)) :
      (0 ≤ e.1 ∧ e.1 ≤ P) ∧ 0 ≤ e.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((orderedEvents_perm _).mem_iff.mp he)
    have hI := Finset.mem_toList.mp hi
    exact ⟨visitTime_range (hθ₀ i hI) (hθP i hI) hs,hw i hI⟩
  intro e he
  refine ⟨relative_nonneg _ 0 (orderedEvents_sorted _) (fun u hu => (H u hu).1.1) e he,
    (relative_at_most _ 0 P le_rfl (fun u hu => (H u hu).1) e he).trans hP,?_⟩
  have hwrel : ∀ (es : List (ℝ × ℝ)) a,
    (∀ x ∈ es, 0 ≤ x.2) → ∀ e ∈ relativeTimes a es, 0 ≤ e.2 := by
    intro es
    induction es with
    | nil => simp [relativeTimes]
    | cons h es ih =>
      obtain ⟨hh,ww⟩ := h
      intro a H' x hx
      rw [relativeTimes,List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact H' (hh,ww) (List.mem_cons_self ..)
      · exact ih hh (fun e he' => H' e (List.mem_cons_of_mem _ he')) x hx
  exact hwrel _ _ (fun u hu => (H u hu).2) e he

theorem covers_from_travel_cutoff {ι : Type*} (I : Finset ι) {P : ℝ}
    (hP : 0 < P) (hPπ : P ≤ π) (θ w : ι → ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i ≤ P)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : 1 < (∑ i ∈ I,w i)/P)
    (htime : (∫ x in (-1:ℝ)..1, ((∑ i ∈ I,w i)/P-capSpeed x)⁻¹) ≤ P) :
    ∃ s ∈ Ioc 0 P, ∀ x y : ℝ, x^2+y^2 ≤ 1 →
      ¬ missesSweep (chronologicalGaps I P θ w s) 1 s x y := by
  by_contra! h
  have hs := actual_missed_implies_all_safe I hPπ θ w hθ₀ hθP hw h
  have hp : ∀ᵐ s ∂phaseMeasure P, -1 < pathState (chronologicalGaps I P θ w s) 1 P := by
    filter_upwards [ae_phase_support P] with s hsp
    obtain ⟨x,y,hxy,hm⟩ := h s hsp
    exact missed_path_gt_neg_one _ (chronological_gaps_admissible I hPπ θ w hθ₀ hθP hw hsp)
      x y hxy 1 s P (by norm_num) le_rfl (proj_unit_range x y s hxy).2 hm hP.le
  exact (not_lt_of_ge htime) (failed_sweep_strict_time_bound I hP θ w hθ₀ hθP
    (fun t _ => hs t) (mean_gt_neg_one I hP θ w hp) ha)

end ConversePlank

/-! ## CapScalar -/
open Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators
namespace ConversePlank

noncomputable def travelIntegral (a : ℝ) : ℝ :=
  ∫ x in (-1:ℝ)..1, (a-capSpeed x)⁻¹

theorem travelIntegral_eq_rational {a : ℝ} (ha : 1 < a) :
    travelIntegral a = a * (∫ x in (-1:ℝ)..1, 2/((a-1)+(a+1)*x^2)) - π := by
  let G := fun x => (a-capSpeed x)⁻¹
  have g : Continuous G := by
    have C : Continuous capSpeed := continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact (continuous_const.sub C).inv₀ (fun x =>
      (sub_pos.mpr ((le_abs_self _).trans_lt ((abs_capSpeed_le x).trans_lt ha))).ne')
  have H (x : ℝ) : a - cos x ≠ 0 := (sub_pos.mpr ((cos_le_one x).trans_lt ha)).ne'
  let K := fun x => (a-cos x)⁻¹
  have k : Continuous K := (continuous_const.sub continuous_cos).inv₀ H
  have ho : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have sub1 := intervalIntegral.integral_comp_mul_deriv (a:= -(π/2)) (b:=π/2)
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn g
  rw [sin_neg,sin_pi_div_two] at sub1
  have HT : travelIntegral a = a * (∫ x in -(π/2)..π/2, K x) - π := by
    change (∫ x in (-1:ℝ)..1, G x) = _
    rw [← sub1]
    have he : (∫ x in -(π/2)..π/2, (G ∘ sin) x * cos x) =
        ∫ x in -(π/2)..π/2, a*K x-1 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ho] at hx
      have hh := cos_nonneg_of_mem_Icc hx
      simp only [Function.comp_apply,G,capSpeed,K]
      rw [show 1-sin x^2=cos x^2 by nlinarith only [sin_sq_add_cos_sq x],
        sqrt_sq hh]
      field_simp [H x]
      <;> ring
    rw [he, intervalIntegral.integral_sub ((k.const_mul a).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp
  let f := fun x : ℝ => 2 * arctan x
  let f' := fun x : ℝ => 2 / (1+x^2)
  have hc : Continuous f' := continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => by positivity)
  have hdf (x : ℝ) : HasDerivAt f (f' x) x := by
    simpa only [f,f',div_eq_mul_inv, one_div, mul_one, one_mul] using (hasDerivAt_arctan x).const_mul 2
  have sub2 := intervalIntegral.integral_comp_mul_deriv (a:=(-1:ℝ)) (b:=1)
    (fun x _ => hdf x) hc.continuousOn k
  have hE₁ : f (-1) = -(π/2) := by
    simp [f,arctan_neg, arctan_one]; ring
  have hE₂ : f 1 = π/2 := by simp [f,arctan_one]; ring
  rw [hE₁,hE₂] at sub2
  rw [HT,← sub2]
  congr 2
  apply intervalIntegral.integral_congr
  intro x _
  have hx : 0 < 1+x^2 := by positivity
  have hy : 0 < (a-1)+(a+1)*x^2 := by
    have := mul_nonneg (show 0 ≤ a+1 by linarith) (sq_nonneg x)
    linarith
  have hcos : cos (2 * arctan x) = (1-x^2)/(1+x^2) := by
    rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  simp only [Function.comp_apply,K,f,f']
  rw [hcos]
  have H' : a - (1-x^2)/(1+x^2) ≠ 0 := by
    rw [← hcos]
    exact H _
  field_simp [hx.ne',hy.ne',H']
  <;> ring

theorem rational_arc_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ x in (-1:ℝ)..1, 2 / (A+B*x^2)) =
      4 / (A*√(B/A)) * arctan (√(B/A)) := by
  let c := √(B/A)
  have hc : 0 < c := sqrt_pos.2 (div_pos hB hA)
  have he : c^2 = B/A := sq_sqrt (div_nonneg hB.le hA.le)
  have hB' : c^2*A = B := (eq_div_iff hA.ne').mp he
  let f := fun x => (2/(A*c)) * arctan (c*x)
  have cont : Continuous (fun x : ℝ => 2/(A+B*x^2)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))
      (fun x => (add_pos_of_pos_of_nonneg hA (mul_nonneg hB.le (sq_nonneg x))).ne')
  have hf (x : ℝ) : HasDerivAt f (2/(A+B*x^2)) x := by
    have H := ((hasDerivAt_arctan (c*x)).comp x ((hasDerivAt_id x).const_mul c)).const_mul (2/(A*c))
    convert H using 1
    all_goals try rfl
    simp only [one_mul,mul_one]
    have hAB : A+B*x^2 ≠ 0 := (add_pos_of_pos_of_nonneg hA (mul_nonneg hB.le (sq_nonneg x))).ne'
    have hcc : (1:ℝ)+(c*x)^2 ≠ 0 := by positivity
    field_simp [hc.ne',hA.ne',hAB,hcc]
    nlinarith only [congrArg (fun t : ℝ => t*x^2) hB']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (cont.intervalIntegrable _ _)]
  change ((2/(A*c)) * arctan (c*1) - (2/(A*c)) * arctan (c*(-1))) = _
  rw [mul_one,mul_neg_one,arctan_neg]
  ring

theorem travelIntegral_closed_form {a : ℝ} (ha : 1 < a) :
    travelIntegral a = a*(4/((a-1)*√((a+1)/(a-1))) *
      arctan (√((a+1)/(a-1)))) - π := by
  rw [travelIntegral_eq_rational ha, rational_arc_integral (sub_pos.mpr ha) (by linarith : 0 < a+1)]

end ConversePlank

/-! ## CapPsi -/
open Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators
namespace ConversePlank

theorem travelIntegral_sec_form {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π/2) :
    travelIntegral (cos ψ)⁻¹ = 2*(π-ψ)/(sin ψ)-π := by
  let a := (cos ψ)⁻¹
  let c := √((a+1)/(a-1))
  let θ := (π-ψ)/2
  have hp := pi_pos
  have hcos₀ := cos_pos_of_mem_Ioo (show ψ ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,h1⟩)
  have hcos₁ : cos ψ < 1 := by
    simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,hp.le⟩)
      (show ψ ∈ Icc 0 π from ⟨h0.le,by linarith⟩) h0
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ha : 1 < a := by rw [show a=1/cos ψ by simp [a,one_div]]; exact (lt_div_iff₀ hcos₀).2 (by simpa using hcos₁)
  have hc : 0 < c := sqrt_pos.2 (div_pos (by linarith) (sub_pos.mpr ha))
  have hc2 : c^2 = (a+1)/(a-1) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hA : (a-1)*cos ψ = 1-cos ψ := by dsimp [a]; field_simp [hcos₀.ne']
  have hB : (a+1)*cos ψ = 1+cos ψ := by dsimp [a]; field_simp [hcos₀.ne']
  have hu : 0 ≤ arctan c := arctan_nonneg.mpr hc.le
  have hv := arctan_lt_pi_div_two c
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ < π/2 := by dsimp [θ]; linarith
  have hθmem : θ ∈ Ioo (-(π/2)) (π/2) := ⟨by linarith,hθ1⟩
  have hcosθ := cos_pos_of_mem_Ioo hθmem
  have hcosu := cos_arctan_pos c
  have hθSq : cos θ ^ 2 = (1-cos ψ)/2 := by
    have H := cos_two_mul θ
    rw [show 2*θ=π-ψ by dsimp [θ]; ring,cos_pi_sub] at H
    linarith only [H]
  have hax : a*cos ψ = 1 := by dsimp [a]; exact inv_mul_cancel₀ hcos₀.ne'
  have huSq : cos (arctan c) ^ 2 = (1-cos ψ)/2 := by
    rw [cos_sq_arctan,hc2]
    have hn : (1:ℝ)+(a+1)/(a-1) ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (by linarith) (by linarith))).ne'
    calc
      _ = ((a-1)*cos ψ)/2 := by
        rw [show 1+(a+1)/(a-1) = (2*a)/(a-1) by field_simp [(sub_pos.mpr ha).ne']; ring]
        field_simp [show a ≠ 0 by linarith,(sub_pos.mpr ha).ne']
        nlinarith only [hax,congrArg (fun x : ℝ => x*(a-1)) hax]
      _ = _ := by rw [hA]
  have hcosEq : cos (arctan c) = cos θ := by
    nlinarith only [hθSq,huSq,hcosθ,hcosu]
  have hangle : arctan c = θ :=
    strictAntiOn_cos.injOn ⟨hu, by linarith⟩ ⟨hθ0, by linarith⟩ hcosEq
  have hAc : (a-1)*c*cos ψ = sin ψ := by
    have hv' : (a-1)*(a+1)*((cos ψ)^2) = 1-cos ψ^2 := by
      calc
        _ = ((a-1)*cos ψ)*((a+1)*cos ψ) := by ring
        _ = _ := by rw [hA,hB]; ring
    have hw : (a-1)*c^2 = a+1 := by rw [hc2]; field_simp [(sub_pos.mpr ha).ne']
    have hv'' : ((a-1)*c*cos ψ)^2 = (sin ψ)^2 := by
      calc
        _ = ((a-1)*c^2)*((a-1)*cos ψ^2) := by ring
        _ = 1-cos ψ^2 := by rw [hw]; nlinarith only [hv']
        _ = _ := by nlinarith only [sin_sq_add_cos_sq ψ]
    have hpos : 0 < (a-1)*c*cos ψ := mul_pos (mul_pos (sub_pos.mpr ha) hc) hcos₀
    nlinarith only [hv'',hpos,hs]
  rw [show travelIntegral (cos ψ)⁻¹ = travelIntegral a from rfl,travelIntegral_closed_form ha]
  change a * (4 / ((a-1)*c) * arctan c)-π = _
  rw [hangle]
  have hAc' : (a-1)*c ≠ 0 := mul_ne_zero (sub_pos.mpr ha).ne' hc.ne'
  have hdivide : a*(4/((a-1)*c))=4/(sin ψ) := by
    have H : a*sin ψ = (a-1)*c := by
      calc
        _ = ((a-1)*c)*(a*cos ψ) := by rw [← hAc]; ring
        _ = _ := by rw [hax,mul_one]
    rw [← H]
    field_simp [show a ≠ 0 by linarith,hs.ne']
  rw [← mul_assoc,hdivide]
  dsimp [θ]
  ring

theorem travelIntegral_at_psi {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π/2)
    (hψ : sin ψ = 1-ψ/π) :
    travelIntegral (cos ψ)⁻¹ = π := by
  rw [travelIntegral_sec_form h0 h1]
  have hp := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hM : sin ψ * π = π-ψ := by
    rw [hψ,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  field_simp [hs.ne']
  nlinarith only [hM]

end ConversePlank

/-! ## CapPlacement -/
open Set MeasureTheory Real
namespace ConversePlank

structure StripPlacement where
  angle : ℝ
  width : ℝ
  upper : ℝ

noncomputable def placeStrips : List (ℝ × ℝ) → ℝ → ℝ → List StripPlacement
  | [],_,_ => []
  | (h,w)::es,c,θ =>
    ⟨θ+h,w,capFlow c h⟩ :: placeStrips es (capFlow c h-w) (θ+h)

def belongs (x y : ℝ) (p : StripPlacement) : Prop :=
  proj x y p.angle ∈ Icc (p.upper-p.width) p.upper

theorem misses_iff_strips (es : List (ℝ × ℝ)) (c θ x y : ℝ) :
    missesSweep es c θ x y ↔ ∀ p ∈ placeStrips es c θ, ¬ belongs x y p := by
  induction es generalizing c θ with
  | nil => simp [missesSweep,placeStrips]
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    simp [missesSweep,placeStrips,belongs,ih]

theorem placement_times (es : List (ℝ × ℝ)) (c θ : ℝ) :
    (placeStrips es c θ).map (fun p => (p.angle,p.width)) =
      (absoluteTimes es).map (fun p => (θ+p.1,p.2)) := by
  induction es generalizing c θ with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h,w⟩ := e
    simp only [placeStrips,absoluteTimes,List.map_cons,List.map_map,ih]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [add_assoc]

noncomputable def foldHalfTurn (θ : ℝ) : ℝ := if θ < π then θ else θ-π

theorem lifted_visit_orientation {θ s : ℝ} (hθ₀ : 0 ≤ θ) (hθP : θ < π) :
    foldHalfTurn (s+visitTime π θ s) = θ := by
  unfold visitTime foldHalfTurn
  by_cases h : s ≤ θ
  · rw [if_pos h, show s+(θ-s)=θ by ring,if_pos hθP]
  · rw [if_neg h,show s+(θ+π-s)=θ+π by ring,if_neg (by linarith)]
    ring

theorem place_preserves_width_orientation {ι : Type*} (I : Finset ι) (θ w : ι → ℝ) (s : ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i < π) :
    ((placeStrips (chronologicalGaps I π θ w s) 1 s).map
      (fun p => (foldHalfTurn p.angle,p.width))).Perm (I.toList.map (fun i => (θ i,w i))) := by
  have E := placement_times (chronologicalGaps I π θ w s) 1 s
  have C := congrArg (List.map (fun e : ℝ × ℝ => (foldHalfTurn e.1,e.2))) E
  simp only [List.map_map,Function.comp_def] at C
  rw [C,chronologicalGaps,absolute_relative,List.map_map]
  have H := (orderedEvents_perm (visits I π θ w s)).map
    (fun p : ℝ × ℝ => (foldHalfTurn (s+(p.1-0)),p.2))
  refine H.trans ?_
  unfold visits
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i hi
  simp [lifted_visit_orientation (hθ₀ i (Finset.mem_toList.mp hi)) (hθP i (Finset.mem_toList.mp hi))]

theorem half_turn_same_unoriented_strip (x y θ u w : ℝ) :
    belongs x y ⟨θ+π,w,u⟩ ↔ belongs x y ⟨θ,w,w-u⟩ := by
  simp only [belongs, proj,cos_add_pi,sin_add_pi, mul_neg,mem_Icc]
  constructor <;> intro H <;> constructor <;> linarith only [H.1,H.2]

end ConversePlank

/-! ## CapFinal -/
open Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators
namespace ConversePlank

theorem travelIntegral_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    travelIntegral b ≤ travelIntegral a := by
  have cont (u : ℝ) (hu : 1 < u) : Continuous (fun x => (u-capSpeed x)⁻¹) := by
    have H : Continuous capSpeed := continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact (continuous_const.sub H).inv₀ (fun x =>
      (sub_pos.mpr ((le_abs_self _).trans_lt ((abs_capSpeed_le x).trans_lt hu))).ne')
  unfold travelIntegral
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((cont b (ha.trans_le hab)).intervalIntegrable _ _)
    ((cont a ha).intervalIntegrable _ _)
  intro x _
  exact inv_anti₀ (sub_pos.mpr ((le_abs_self _).trans_lt ((abs_capSpeed_le x).trans_lt ha)))
    (sub_le_sub_right hab _)

theorem psi_exists : ∃ ψ ∈ Ioo (0:ℝ) (π/2), sin ψ = 1-ψ/π := by
  let f := fun ψ => sin ψ+ψ/π
  have hf : Continuous f := continuous_sin.add (continuous_id.div_const π)
  have hlo : f 0 = 0 := by simp [f]
  have hhi : f (π/2) = 3/2 := by
    dsimp [f]
    rw [sin_pi_div_two]
    field_simp [pi_pos.ne']
    ring
  have hin : (1:ℝ) ∈ Icc (f 0) (f (π/2)) := by rw [hlo,hhi]; norm_num
  obtain ⟨ψ,hψ,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ π/2 by positivity) hf.continuousOn hin
  have hn0 : ψ ≠ 0 := fun e => by rw [e,hlo] at h; norm_num at h
  have hn1 : ψ ≠ π/2 := fun e => by rw [e,hhi] at h; norm_num at h
  exact ⟨ψ, ⟨lt_of_le_of_ne hψ.1 hn0.symm,lt_of_le_of_ne hψ.2 hn1⟩,by dsimp [f] at h; linarith⟩

theorem translates_cover_unit_disk {ι : Type*} (I : Finset ι) (θ w : ι → ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i < π) (hw : ∀ i ∈ I, 0 ≤ w i)
    {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π/2) (hψ : sin ψ = 1-ψ/π)
    (hW : π / cos ψ ≤ ∑ i ∈ I, w i) :
    ∃ placements : List StripPlacement,
      (placements.map (fun p => (foldHalfTurn p.angle,p.width))).Perm (I.toList.map (fun i => (θ i,w i))) ∧
      ∀ x y : ℝ, x^2+y^2 ≤ 1 → ∃ p ∈ placements, belongs x y p := by
  let a := (∑ i ∈ I,w i)/π
  have hcos₀ := cos_pos_of_mem_Ioo (show ψ ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],h1⟩)
  have hcos₁ : cos ψ < 1 := by
    simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show ψ ∈ Icc 0 π from ⟨h0.le,by linarith [pi_pos]⟩) h0
  have ha0 : 1 < (cos ψ)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hcos₀).2 (by simpa using hcos₁)
  have haa : (cos ψ)⁻¹ ≤ a := by
    apply (le_div_iff₀ pi_pos).2
    simpa [div_eq_mul_inv,mul_comm] using hW
  have ht : travelIntegral a ≤ π :=
    (travelIntegral_antitone ha0 haa).trans_eq (travelIntegral_at_psi h0 h1 hψ)
  obtain ⟨s,_,hs⟩ := covers_from_travel_cutoff I pi_pos le_rfl θ w hθ₀
    (fun i hi => (hθP i hi).le) hw (ha0.trans_le haa) ht
  refine ⟨_,place_preserves_width_orientation I θ w s hθ₀ hθP,?_⟩
  intro x y hxy
  by_contra! hh
  exact hs x y hxy ((misses_iff_strips _ 1 s x y).mpr hh)

def scaleStrip (R : ℝ) (p : StripPlacement) : StripPlacement :=
  ⟨p.angle,R*p.width,R*p.upper⟩

theorem translates_cover_disk {ι : Type*} (I : Finset ι) (θ w : ι → ℝ)
    (hθ₀ : ∀ i ∈ I, 0 ≤ θ i) (hθP : ∀ i ∈ I, θ i < π) (hw : ∀ i ∈ I, 0 ≤ w i)
    {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π/2) (hψ : sin ψ = 1-ψ/π) {R : ℝ} (hR : 0 < R)
    (hW : R*(π / cos ψ) ≤ ∑ i ∈ I, w i) :
    ∃ placements : List StripPlacement,
      (placements.map (fun p => (foldHalfTurn p.angle,p.width))).Perm (I.toList.map (fun i => (θ i,w i))) ∧
      ∀ x y : ℝ, x^2+y^2 ≤ R^2 → ∃ p ∈ placements, belongs x y p := by
  let v := fun i => w i/R
  have H : π/cos ψ ≤ ∑ i ∈ I, v i := by
    simp only [v,← Finset.sum_div]
    exact (le_div_iff₀ hR).2 (by simpa [mul_comm] using hW)
  obtain ⟨L,hL,hcov⟩ := translates_cover_unit_disk I θ v hθ₀ hθP
    (fun i hi => div_nonneg (hw i hi) hR.le) h0 h1 hψ H
  refine ⟨L.map (scaleStrip R),?_,?_⟩
  · have hh := hL.map (fun t : ℝ × ℝ => (t.1,R*t.2))
    simp only [List.map_map,Function.comp_def,scaleStrip] at hh ⊢
    convert hh using 1
    apply List.map_congr_left
    intro i _
    simp [v]; field_simp [hR.ne']
  · intro x y hxy
    have Hxy : (x/R)^2+(y/R)^2 ≤ 1 := by
      rw [div_pow,div_pow,← add_div]
      exact (div_le_iff₀ (sq_pos_of_pos hR)).2 (by simpa using hxy)
    obtain ⟨p,hp,hpc⟩ := hcov _ _ Hxy
    refine ⟨scaleStrip R p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    have E : proj (x/R) (y/R) p.angle = proj x y p.angle/R := by
      unfold proj
      ring
    rw [belongs,E,mem_Icc] at hpc
    change R*p.upper-R*p.width ≤ proj x y p.angle ∧ proj x y p.angle ≤ R*p.upper
    constructor
    · have h := (le_div_iff₀ hR).1 hpc.1
      linarith only [h]
    · have h := (div_le_iff₀ hR).1 hpc.2
      simpa only [mul_comm] using h

end ConversePlank

#print axioms ConversePlank.translates_cover_disk
#print axioms ConversePlank.psi_exists
