import Estimator
import Uniform
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {F : Hist Ω} {W g : ℕ→RV Ω} {fb : RV Ω} {a B : ℝ}

theorem avgW_shift {n : ℕ} (hn : 0<n) (W : ℕ→RV Ω) (w : Ω) :
    avgRV n (Wseq W) w=avgRV n W w-1 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  change sumN n (fun i=>W i w-1)/(n:ℝ)=sumN n (fun i=>W i w)/n-1
  rw [sumN_sub,sumN_const,mul_one,sub_div,div_self hn'.ne']

theorem ImpModel.key_sq (M : ImpModel μ F W g fb a B) (ha : 0<a) {n : ℕ} (hn : 0<n) (w : Ω) :
    (scaledErr n W g fb w)^2≤(2*B^2/a^2)*((scRV n (Hseq W g) w)^2+(scRV n (Vseq W g a) w)^2) := by
  let X := scaledErr n W g fb w
  let U := scRV n (Hseq W g) w
  let V := scRV n (Vseq W g a) w
  have hh : a*|X|≤B*(|U|+|V|) := M.key hn w
  have H := pow_le_pow_left₀ (mul_nonneg ha.le (abs_nonneg _)) hh 2
  rw [mul_pow,mul_pow,sq_abs] at H
  have HUV : (|U|+|V|)^2≤2*(U^2+V^2) := by nlinarith [sq_nonneg (|U|-|V|),sq_abs U,sq_abs V]
  have H2 := H.trans (mul_le_mul_of_nonneg_left HUV (sq_nonneg B))
  change X^2≤(2*B^2/a^2)*(U^2+V^2)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos ha)).2 (by nlinarith)

theorem ImpModel.key_set [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) (ha : 0<a) {n : ℕ} (hn : 0<n) (s : Set Ω) :
    sqMom (μ.restrict s) (scaledErr n W g fb)≤(2*B^2/a^2)*
      (sqMom (μ.restrict s) (scRV n (Hseq W g))+sqMom (μ.restrict s) (scRV n (Vseq W g a))) := by
  let C := 2*B^2/a^2
  have hX := (M.scaledErr_sqInt n).2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have hU := (sqInt_scRV (M.sqH hSq) n).2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have hV := (sqInt_scRV (M.sqV hSq) n).2.mono_measure (Measure.restrict_le_self (μ:=μ) (s:=s))
  have H := ex_mono hX ((hU.add hV).const_mul C) (Eventually.of_forall (M.key_sq ha hn))
  change sqMom (μ.restrict s) (scaledErr n W g fb)≤ex (μ.restrict s)
    (fun w=>C*((scRV n (Hseq W g) w)^2+(scRV n (Vseq W g a) w)^2)) at H
  rw [ex_scale,ex_add hU hV] at H
  exact H

theorem ImpModel.good_mom_diff (M : ImpModel μ F W g fb a B) {n : ℕ} (hn : 0<n)
    {δ : ℝ} (hd0 : 0≤δ) (hd1 : δ≤1/2) (w : Ω) (hw : |avgRV n (Wseq W) w|≤δ) :
    |(scaledErr n W g fb w)^2-(scRV n (Hseq W g) w)^2|≤10*δ*(scRV n (Hseq W g) w)^2 := by
  have H := hw
  rw [avgW_shift hn] at H
  have hp : 0<avgRV n W w := by linarith [(abs_le.mp H).1]
  have E := good_eq hn (fun i=>W i w) (fun i=>g i w) (fb w) hp
  change scaledErr n W g fb w=scRV n (Hseq W g) w/avgRV n W w at E
  rw [E]
  exact good_sq_bound hd0 hd1 H

theorem ImpModel.diff_moment_bound [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hSq : SqInt μ (Hseq W g 0)) {n : ℕ} (hn : 0<n)
    {δ : ℝ} (hd0 : 0≤δ) (hd1 : δ≤1/2) :
    let s := {w | δ < |avgRV n (Wseq W) w| }
    |sqMom μ (scaledErr n W g fb)-sqMom μ (scRV n (Hseq W g))|≤
      10*δ*sqMom μ (scRV n (Hseq W g))+
      sqMom (μ.restrict s) (scaledErr n W g fb)+sqMom (μ.restrict s) (scRV n (Hseq W g)) := by
  let s := {w | δ < |avgRV n (Wseq W) w| }
  let X := scaledErr n W g fb
  let U := scRV n (Hseq W g)
  have hs : MeasurableSet s := by
    simpa only [s,Real.norm_eq_abs] using
      (measurableSet_lt measurable_const (avg_meas M.mdsW.meas n).norm : MeasurableSet {w | δ<‖avgRV n (Wseq W) w‖})
  have hX := M.scaledErr_sqInt n
  have hU := sqInt_scRV (M.sqH hSq) n
  have bound (w : Ω) : |X w^2-U w^2|≤10*δ*U w^2+s.indicator (fun w=>X w^2+U w^2) w := by
    by_cases hw : w∈s
    · rw [indicator_of_mem hw,abs_le]
      constructor <;> nlinarith [sq_nonneg (X w),sq_nonneg (U w),mul_nonneg (by positivity : 0≤10*δ) (sq_nonneg (U w))]
    · rw [indicator_of_notMem hw,add_zero]
      exact M.good_mom_diff hn hd0 hd1 w (le_of_not_gt hw)
  have H := ex_mono (hX.2.sub hU.2).abs
    ((hU.2.const_mul (10*δ)).add ((hX.2.add hU.2).indicator hs))
    (Eventually.of_forall bound)
  change ex μ (fun w=>|X w^2-U w^2|)≤ex μ (fun w=>10*δ*U w^2+s.indicator (fun w=>X w^2+U w^2) w) at H
  have hi : Integrable (s.indicator (fun w=>X w^2+U w^2)) μ := (hX.2.add hU.2).indicator hs
  rw [ex_add (f:=fun w=>10*δ*U w^2) (hU.2.const_mul (10*δ)) hi,ex_scale] at H
  have Hs : ex μ (s.indicator (fun w=>X w^2+U w^2))=sqMom (μ.restrict s) X+sqMom (μ.restrict s) U := by
    unfold sqMom ex
    rw [integral_indicator hs,integral_add (hX.2.mono_measure Measure.restrict_le_self) (hU.2.mono_measure Measure.restrict_le_self)]
  rw [Hs] at H
  have Habs := abs_integral_le_integral_abs (μ:=μ) (f:=fun w=>X w^2-U w^2)
  change |ex μ (fun w=>X w^2-U w^2)|≤ex μ (fun w=>|X w^2-U w^2|) at Habs
  rw [ex_sub hX.2 hU.2] at Habs
  exact (Habs.trans H).trans_eq (by simp only [sqMom,s,X,U]; ring)

theorem ImpModel.limit_positive [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hCE : BoundedCE μ) (hSq : SqInt μ (Hseq W g 0)) (ha : 0<a) :
    Tendsto (fun n : ℕ=>(n:ℝ)*sqMom μ (errRV n W g fb)) atTop (𝓝 (sqMom μ (Hseq W g 0))) := by
  let v := sqMom μ (Hseq W g 0)
  let C := 2*B^2/a^2
  have hv : 0≤v := sqMom_nonneg μ _
  have hC : 0≤C := by positivity
  have hU := stationary_uniform_sq hCE M.mdsH (M.sqH hSq) M.lawH
  have hV := stationary_uniform_sq hCE M.mdsV (M.sqV hSq) M.lawV
  refine Metric.tendsto_nhds.2 ?_
  intro ε he
  let δ := min (1/4:ℝ) (ε/(40*(v+1)))
  have hd : 0<δ := lt_min (by norm_num) (by positivity)
  have hd1 : δ≤1/2 := (min_le_left _ _).trans (by norm_num)
  let e := ε/(4*(2*C+1))
  have hE : 0<e := by positivity
  obtain ⟨ηU,hηU,HU⟩ := hU e hE
  obtain ⟨ηV,hηV,HV⟩ := hV e hE
  have hη : 0<min ηU ηV := lt_min hηU hηV
  filter_upwards [wlln_small_bad hCE M.mdsW M.lawW hd hη] with n hn
  let s := {w | δ < |avgRV n (Wseq W) w| }
  have hs : MeasurableSet s := by
    simpa only [s,Real.norm_eq_abs] using
      (measurableSet_lt measurable_const (avg_meas M.mdsW.meas n).norm : MeasurableSet {w | δ<‖avgRV n (Wseq W) w‖})
  have HUn := HU n hn.1 s hs (hn.2.trans (min_le_left _ _))
  have HVn := HV n hn.1 s hs (hn.2.trans (min_le_right _ _))
  have HX := M.key_set hSq ha hn.1 s
  change sqMom (μ.restrict s) (scaledErr n W g fb)≤C*
    (sqMom (μ.restrict s) (scRV n (Hseq W g))+sqMom (μ.restrict s) (scRV n (Vseq W g a))) at HX
  have HX' : sqMom (μ.restrict s) (scaledErr n W g fb)≤C*(e+e) :=
    HX.trans (mul_le_mul_of_nonneg_left (add_le_add HUn HVn) hC)
  have Hd := M.diff_moment_bound hSq hn.1 hd.le hd1
  change |sqMom μ (scaledErr n W g fb)-sqMom μ (scRV n (Hseq W g))|≤
    10*δ*sqMom μ (scRV n (Hseq W g))+
      sqMom (μ.restrict s) (scaledErr n W g fb)+sqMom (μ.restrict s) (scRV n (Hseq W g)) at Hd
  rw [scaledErr_mom,M.scaledH_mom hSq hn.1] at Hd
  have Hδ : 10*δ*v≤ε/4 := by
    have H := (le_div_iff₀ (show 0<40*(v+1) by positivity)).1 (min_le_right (1/4:ℝ) (ε/(40*(v+1))))
    nlinarith [hd.le]
  have Heq : C*(e+e)+e=ε/4 := by
    unfold e
    field_simp [show 2*C+1≠0 by positivity] <;> ring
  change |(n:ℝ)*sqMom μ (errRV n W g fb)-v|≤10*δ*v+
    sqMom (μ.restrict s) (scaledErr n W g fb)+sqMom (μ.restrict s) (scRV n (Hseq W g)) at Hd
  rw [Real.dist_eq]
  change |(n:ℝ)*sqMom μ (errRV n W g fb)-v|<ε
  linarith

theorem ImpModel.limit [IsProbabilityMeasure μ] (M : ImpModel μ F W g fb a B)
    (hCE : BoundedCE μ) (hSq : SqInt μ (Hseq W g 0)) :
    Tendsto (fun n : ℕ=>(n:ℝ)*sqMom μ (errRV n W g fb)) atTop (𝓝 (sqMom μ (Hseq W g 0))) := by
  rcases M.nonnega.eq_or_lt with hz|ha
  · have HZ := M.meanZ 0
    rw [←hz] at HZ
    have HI := (M.mdsH.int 0).abs
    have HZ' : ex μ (fun w=>|Hseq W g 0 w|)=0 := by
      simpa only [abs_Hseq M] using HZ
    have HE := (integral_eq_zero_iff_of_nonneg (fun _=>abs_nonneg _) HI).1 HZ'
    have Hv : sqMom μ (Hseq W g 0)=0 := by
      unfold sqMom
      rw [ex_congr (g:=fun _=>0) (HE.mono fun w hw=>by rw [abs_eq_zero.1 hw]; norm_num),ex_const]
    have Herr (n : ℕ) : sqMom μ (errRV n W g fb)=0 := by
      unfold sqMom
      rw [ex_congr (g:=fun _=>0) ((M.zero_error hz.symm n).mono fun w hw=>by rw [hw]; norm_num),ex_const]
    simp_rw [Herr,mul_zero,Hv]
    exact tendsto_const_nhds
  · exact M.limit_positive hCE hSq ha

end RS
