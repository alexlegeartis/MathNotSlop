import Lebesgue
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

def pospart (x : ℝ) : ℝ := max x 0

theorem clip_lipschitz (x a : ℝ) : |pospart (x+a)-pospart x|≤|a| := by
  unfold pospart
  simpa using abs_max_sub_max_le_abs (x+a) x 0

theorem clip_small_exact {x a : ℝ} (h : |a|< |x|) :
    pospart (x+a)-pospart x=(if 0<x then a else 0) := by
  have ha := abs_lt.mp h
  by_cases hx : 0<x
  · rw [abs_of_pos hx] at ha
    rw [if_pos hx,pospart,pospart,max_eq_left (by linarith),max_eq_left hx.le]
    ring
  · have hx' : x≤0 := le_of_not_gt hx
    rw [abs_of_nonpos hx'] at ha
    rw [if_neg hx,pospart,pospart,max_eq_right (by linarith),max_eq_right hx']
    ring

-- Differentiating a clipped integral after subtracting the correct active-set term.
-- The actual difference quotient of the residual goes to zero by DCT, despite the
-- moving zero set. Only continuity and a uniform local O(|t|) estimate are required.
theorem clipped_integral_derivative {K : Set ℝ} (hK : IsCompact K)
    {l u : ℝ} (hsub : Ioo l u⊆K)
    (f : ℝ→ℝ) (a : ℝ→ℝ→ℝ) {C d : ℝ}
    (hC : 0≤C)
    (hf : ContinuousOn f K)
    (ha : ∀ᶠ t in 𝓝 0,ContinuousOn (a t) K ∧ ∀ y∈K,|a t y|≤C * |t|)
    (ha0 : ∀ y∈K,a 0 y=0)
    (hactive : ∀ y∈K,(0<f y ↔ y∈Ioo l u))
    (hzero : ∀ y∈K,y≠l→y≠u→f y≠0)
    (hL : HasDerivAt (fun t=>∫ y in Ioo l u,a t y) d 0) :
    HasDerivAt (fun t=>∫ y in K,pospart (f y+a t y)) d 0 := by
  let μ : Measure ℝ := volume.restrict K
  letI : IsFiniteMeasure μ := ⟨by rw [show μ univ=volume K by simp [μ]]; exact hK.measure_lt_top⟩
  let P := Ioo l u
  let F : ℝ→ℝ→ℝ := fun t y=>pospart (f y+a t y)
  let F₀ : ℝ→ℝ := fun y=>pospart (f y)
  let A : ℝ→ℝ→ℝ := fun t=>P.indicator (a t)
  let E : ℝ→ℝ→ℝ := fun t y=>(F t y-F₀ y-A t y)/t
  have hP : MeasurableSet P := measurableSet_Ioo
  have hpos : Continuous pospart := continuous_id.max continuous_const
  have hF₀ : Integrable F₀ μ := hpos.comp_continuousOn hf |>.integrableOn_compact hK
  have hInt : ∀ᶠ t in 𝓝 0,Integrable (F t) μ ∧ Integrable (A t) μ := by
    filter_upwards [ha] with t ht
    have hFi : Integrable (F t) μ := (hpos.comp_continuousOn (hf.add ht.1)).integrableOn_compact hK
    have hai : Integrable (a t) μ := ht.1.integrableOn_compact hK
    exact ⟨hFi,hai.indicator hP⟩
  have hInt' := hInt.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ha' := ha.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hEm : ∀ᶠ t in 𝓝[≠] (0:ℝ), AEStronglyMeasurable (E t) μ := by
    filter_upwards [hInt'] with t ht
    exact (((ht.1.sub hF₀).sub ht.2).div_const t).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝[≠] (0:ℝ),∀ᵐ y ∂μ, ‖E t y‖≤2*C := by
    have hne : ∀ᶠ t in 𝓝[≠] (0:ℝ), t≠0 := by
      exact self_mem_nhdsWithin
    filter_upwards [hne,ha'] with t ht hta
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    have h1 := clip_lipschitz (f y) (a t y)
    have h2 : |A t y|≤|a t y| := by
      by_cases h : y∈P
      · simp [A,h]
      · simp [A,h]
    have h3 : |F t y-F₀ y-A t y|≤2 * |a t y| := by
      have hh := abs_sub (F t y-F₀ y) (A t y)
      change |F t y-F₀ y|≤|a t y| at h1
      linarith
    have ht' : 0< |t| := abs_pos.mpr ht
    rw [Real.norm_eq_abs]
    change |(F t y-F₀ y-A t y)/t|≤2*C
    rw [abs_div]
    apply (div_le_iff₀ ht').mpr
    exact h3.trans (by nlinarith [hta.2 y hy])
  have hlim : ∀ᵐ y ∂μ,Tendsto (fun t=>E t y) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    filter_upwards [ae_restrict_mem hK.measurableSet,μ.ae_ne l,μ.ae_ne u] with y hy hyl hyu
    have hy0 := hzero y hy hyl hyu
    have hp : 0< |f y| := abs_pos.mpr hy0
    have htend : Tendsto (fun t : ℝ=>C * |t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ=>C * |t|) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hsmall : ∀ᶠ t in 𝓝[≠] (0:ℝ), C * |t|< |f y| := htend.eventually (gt_mem_nhds hp)
    have hz : ∀ᶠ t in 𝓝[≠] (0:ℝ),E t y=0 := by
      filter_upwards [hsmall,ha'] with t ht hta
      have hsmall' : |a t y|< |f y| := (hta.2 y hy).trans_lt ht
      have hclip := clip_small_exact hsmall'
      have hA : A t y=(if 0<f y then a t y else 0) := by
        by_cases h : 0<f y
        · have hh : y∈P := (hactive y hy).mp h
          simp [A,h,hh]
        · have hh : y∉P := fun hmem=>h ((hactive y hy).mpr hmem)
          simp [A,h,hh]
      change (pospart (f y+a t y)-pospart (f y)-A t y)/t=0
      rw [hclip,←hA,sub_self,zero_div]
    exact tendsto_const_nhds.congr' (hz.mono fun _ h=>h.symm)
  have hD := tendsto_integral_filter_of_dominated_convergence (bound:=fun _ : ℝ=>2*C)
    hEm hbound (integrable_const _) hlim
  have hD' : Tendsto (fun t=>∫ y,E t y ∂μ) (𝓝[≠] (0:ℝ)) (𝓝 0) := by simpa using hD
  have hAint (t : ℝ) : (∫ y,A t y ∂μ)=∫ y in P,a t y := by
    unfold A μ
    rw [integral_indicator hP,Measure.restrict_restrict hP,inter_eq_left.mpr hsub]
  have h0F : (∫ y,F 0 y ∂μ)=(∫ y,F₀ y ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    simp [F,F₀,ha0 y hy]
  have h0A : (∫ y in P,a 0 y)=0 := by
    have hme : ∀ᵐ y ∂volume.restrict P,a 0 y=0 := by
      filter_upwards [ae_restrict_mem hP] with y hy using ha0 y (hsub hy)
    exact (integral_congr_ae hme).trans (by simp)
  have hL' : Tendsto (fun t=>(∫ y in P,a t y)/t) (𝓝[≠] (0:ℝ)) (𝓝 d) := by
    have h := hL.tendsto_slope_zero
    have h0A' : (∫ y in Ioo l u,a 0 y)=0 := h0A
    simpa only [zero_add,h0A',sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm,P] using h
  have hsum := hD'.add hL'
  rw [zero_add] at hsum
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply hsum.congr'
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), t≠0 := self_mem_nhdsWithin
  filter_upwards [hInt',hn] with t ht ht0
  rw [show (∫ y,E t y ∂μ)=((∫ y,F t y ∂μ)-(∫ y,F₀ y ∂μ)-(∫ y,A t y ∂μ))/t by
    unfold E
    rw [integral_div]
    have hs1 := integral_sub (f:=fun y=>F t y-F₀ y) (g:=A t) (ht.1.sub hF₀) ht.2
    have hs2 := integral_sub (f:=F t) (g:=F₀) ht.1 hF₀
    rw [hs2] at hs1
    exact congrArg (fun x : ℝ=>x/t) hs1]
  rw [hAint,←h0F]
  simp only [zero_add,smul_eq_mul]
  change ((∫ y,F t y ∂μ)-(∫ y,F 0 y ∂μ)-(∫ y in P,a t y))/t+
    (∫ y in P,a t y)/t=t⁻¹*((∫ y,F t y ∂μ)-(∫ y,F 0 y ∂μ))
  field_simp
  ring

-- A continuous chord endpoint on an enlarged interval gives the exact difference-of-endpoint
-- derivative for translation of its integral on a fixed interior interval.
theorem shifted_interval_derivative {b : ℝ→ℝ} {a z l u : ℝ}
    (hl : a<l) (hu : u<z) (hlu : l<u)
    (hc : ContinuousOn b (Icc a z)) :
    HasDerivAt (fun t=>∫ y in Ioo l u,b (y+t)-b y) (b u-b l) 0 := by
  -- First extend b continuously by clamping to the larger closed interval.
  let f : ℝ→ℝ := fun x=>b (max a (min z x))
  have haz : a≤z := by linarith
  have hn : ∀ x : ℝ,max a (min z x)∈Icc a z := fun x=>⟨le_max_left _ _,max_le haz (min_le_left _ _)⟩
  have hf : Continuous f := hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hn
  have he (x : ℝ) (hx : x∈Icc a z) : f x=b x := by simp [f,min_eq_right hx.2,max_eq_right hx.1]
  let F : ℝ→ℝ := fun t=>∫ x in a..t,f x
  have hFl : HasDerivAt F (f l) l := hf.integral_hasStrictDerivAt _ _ |>.hasDerivAt
  have hFu : HasDerivAt F (f u) u := hf.integral_hasStrictDerivAt _ _ |>.hasDerivAt
  have h1 : HasDerivAt (fun t=>F (u+t)-F (l+t)-(F u-F l)) (f u-f l) 0 := by
    have hdu : HasDerivAt (fun t : ℝ=>u+t) 1 0 := (hasDerivAt_id 0).const_add u
    have hdl : HasDerivAt (fun t : ℝ=>l+t) 1 0 := (hasDerivAt_id 0).const_add l
    have hu' : HasDerivAt F (f u) (u+(0:ℝ)) := by simpa using hFu
    have hl' : HasDerivAt F (f l) (l+(0:ℝ)) := by simpa using hFl
    have h1 := hu'.comp 0 hdu
    have h2 := hl'.comp 0 hdl
    simpa [Function.comp_def] using (h1.sub h2).sub_const (F u-F l)
  have hEq : ∀ᶠ t in 𝓝 (0:ℝ),(∫ y in Ioo l u,b (y+t)-b y)=F (u+t)-F (l+t)-(F u-F l) := by
    have hpos : 0<min (l-a) (z-u) := lt_min (by linarith) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hpos] with t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    have ht1 := abs_lt.mp ht
    have hdom (y : ℝ) (hy : y∈Ioo l u) : y∈Icc a z ∧ y+t∈Icc a z := by
      exact ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,⟨by linarith [hy.1,min_le_left (l-a) (z-u),ht1.1],
        by linarith [hy.2,min_le_right (l-a) (z-u),ht1.2]⟩⟩
    have hEqInt : (∫ y in Ioo l u,b (y+t)-b y) = ∫ y in Ioo l u,f (y+t)-f y := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      change b (y+t)-b y=f (y+t)-f y
      rw [he _ (hdom y hy).1,he _ (hdom y hy).2]
    have hint : IntervalIntegrable (fun y=>f (y+t)) volume l u :=
      (show Continuous (fun y=>f (y+t)) from hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [hEqInt,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlu.le,
      intervalIntegral.integral_sub hint (hf.intervalIntegrable _ _),intervalIntegral.integral_comp_add_right]
    have hfun (x y : ℝ) : (∫ z in x..y,f z)=F y-F x := by
      unfold F
      have h := intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ:=volume) a x) (hf.intervalIntegrable x y)
      linarith
    rw [hfun,hfun]
  have h2 := h1.congr_of_eventuallyEq hEq
  simpa only [he l ⟨hl.le,by linarith⟩,he u ⟨by linarith,hu.le⟩] using h2

#print axioms clipped_integral_derivative
#print axioms shifted_interval_derivative
end
end PrescribedRectangle
