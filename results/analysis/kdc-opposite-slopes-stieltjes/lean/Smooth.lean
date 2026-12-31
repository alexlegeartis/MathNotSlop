import Surplus
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval
namespace KDC

noncomputable def raw (z ε t : ℝ) := Real.sqrt ((t-z)^2+ε^2)
noncomputable def slope (z ε t : ℝ) := (t-z)/raw z ε t
theorem raw_pos (z : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) : 0<raw z ε t :=
  Real.sqrt_pos.2 (by nlinarith [sq_nonneg (t-z)])
theorem raw_sq (z ε t : ℝ) : (raw z ε t)^2=(t-z)^2+ε^2 := Real.sq_sqrt (by positivity)
theorem raw_deriv (z : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    HasDerivAt (raw z ε) (slope z ε t) t := by
  have hh : HasDerivAt (fun x:ℝ=>(x-z)^2+ε^2) (2*(t-z)) t := by
    simpa [id] using! (((hasDerivAt_id t).sub_const z).pow 2).add_const (ε^2)
  have hh' := hh.sqrt (by nlinarith [sq_nonneg (t-z)])
  change HasDerivAt (raw z ε) (2*(t-z)/(2*raw z ε t)) t at hh'
  convert hh' using 1
  unfold slope
  field_simp [ne_of_gt (raw_pos z hε t)]

theorem raw_smooth (z : ℝ) {ε : ℝ} (hε : 0<ε) : ContDiff ℝ ⊤ (raw z ε) := by
  unfold raw
  apply ContDiff.sqrt (by fun_prop)
  intro x
  nlinarith [sq_nonneg (x-z)]

theorem slope_deriv (z : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    HasDerivAt (slope z ε) (ε^2/(raw z ε t)^3) t := by
  have hh := ((hasDerivAt_id t).sub_const z).div (raw_deriv z hε t) (ne_of_gt (raw_pos z hε t))
  have hh' : HasDerivAt (slope z ε) ((raw z ε t-(t-z)*slope z ε t)/raw z ε t^2) t := by
    simpa [slope,id] using! hh
  have he : (raw z ε t-(t-z)*slope z ε t)/raw z ε t^2=ε^2/(raw z ε t)^3 := by
    unfold slope
    field_simp [ne_of_gt (raw_pos z hε t)]
    nlinarith [raw_sq z ε t]
  rwa [he] at hh' 

theorem slope_strictMono (z : ℝ) {ε : ℝ} (hε : 0<ε) : StrictMono (slope z ε) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(slope_deriv z hε t).deriv]
  exact div_pos (pow_pos hε _) (pow_pos (raw_pos z hε t) _)

noncomputable def A (P : Data) (z ε : ℝ) := 2*P.s/(slope z ε P.b-slope z ε P.a)
noncomputable def B (P : Data) (z ε : ℝ) := -P.s-A P z ε*slope z ε P.a
noncomputable def approx (P : Data) (z ε t : ℝ) := A P z ε*raw z ε t+B P z ε*t
theorem A_pos (P : Data) (z : ℝ) {ε : ℝ} (hε : 0<ε) : 0<A P z ε := by
  unfold A
  exact div_pos (by linarith [P.hs]) (sub_pos.mpr (slope_strictMono z hε P.hab))

noncomputable def approxSlope (P : Data) (z ε t : ℝ) := A P z ε*slope z ε t+B P z ε

theorem approx_deriv (P : Data) (z : ℝ) {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    HasDerivAt (approx P z ε) (approxSlope P z ε t) t := by
  unfold approx approxSlope
  simpa [id] using! ((raw_deriv z hε t).const_mul (A P z ε)).add ((hasDerivAt_id t).const_mul (B P z ε))

theorem approxSlope_a (P : Data) (z ε : ℝ) : approxSlope P z ε P.a = -P.s := by
  unfold approxSlope B; ring
theorem approxSlope_b (P : Data) (z : ℝ) {ε : ℝ} (hε : 0<ε) : approxSlope P z ε P.b = P.s := by
  have hn := ne_of_gt (sub_pos.mpr (slope_strictMono z hε P.hab))
  unfold approxSlope B A
  field_simp [hn]
  ring

theorem approx_admissible (P : Data) (z : ℝ) {ε : ℝ} (hε : 0<ε) :
    SmoothAdmissible P (approx P z ε) := by
  have hd : Differentiable ℝ (approx P z ε) := fun t=>(approx_deriv P z hε t).differentiableAt
  have hm : Monotone (deriv (approx P z ε)) := by
    intro x y hxy
    rw [(approx_deriv P z hε x).deriv,(approx_deriv P z hε y).deriv]
    unfold approxSlope
    have hh := (slope_strictMono z hε).monotone hxy
    exact add_le_add_left (mul_le_mul_of_nonneg_left hh (A_pos P z hε).le) _
  have hc : ConvexOn ℝ univ (approx P z ε) := hm.convexOn_univ_of_deriv hd
  refine ⟨⟨hc.subset (subset_univ _) (I_convex P),hd.differentiableOn,?_,?_⟩,?_⟩
  · rw [(approx_deriv P z hε P.a).hasDerivWithinAt.derivWithin (I_unique P _ (I_a P)),approxSlope_a]
  · rw [(approx_deriv P z hε P.b).hasDerivWithinAt.derivWithin (I_unique P _ (I_b P)),approxSlope_b P z hε]
  · exact ((contDiff_const.mul (raw_smooth z hε)).add (contDiff_const.mul contDiff_id)).contDiffOn

noncomputable def eps (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem eps_pos (n : ℕ) : 0<eps n := by unfold eps; positivity
theorem eps_le_one (n : ℕ) : eps n≤1 := by unfold eps; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
theorem eps_limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem raw_limit (z t : ℝ) :
    Tendsto (fun n=>raw z (eps n) t) atTop (𝓝 |t-z|) := by
  have h := (tendsto_const_nhds (x:=(t-z)^2)).add (eps_limit.pow 2)
  have h' := (Real.continuous_sqrt.continuousAt (x:=(t-z)^2+0^2)).tendsto.comp h
  simpa [raw,Function.comp_def,Real.sqrt_sq_eq_abs] using h'

theorem slope_limit (z t : ℝ) (hne : t≠z) :
    Tendsto (fun n=>slope z (eps n) t) atTop (𝓝 (signK t z)) := by
  have h := (tendsto_const_nhds (x:=t-z)).div (raw_limit z t) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
  have he : (t-z)/|t-z|=signK t z := by
    unfold signK
    by_cases hlt : z<t
    · rw [if_pos hlt,abs_of_pos (sub_pos.mpr hlt),div_self (sub_ne_zero.mpr hne)]
    · rw [if_neg hlt,abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt hlt) hne))]
      field_simp [sub_ne_zero.mpr hne]
  rw [← he]
  exact h

theorem A_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b) :
    Tendsto (fun n=>A P z (eps n)) atTop (𝓝 P.s) := by
  have ha := slope_limit z P.a (ne_of_lt hz.1)
  have hb := slope_limit z P.b (ne_of_gt hz.2)
  simp [signK,not_lt_of_ge hz.1.le,hz.2] at ha hb
  have hh := (tendsto_const_nhds (x:=2*P.s)).div (hb.sub ha) (by norm_num)
  change Tendsto (fun n=>A P z (eps n)) atTop (𝓝 (2*P.s/(1-(-1)))) at hh
  rwa [show 2*P.s/(1-(-1))=P.s by ring] at hh

theorem B_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b) :
    Tendsto (fun n=>B P z (eps n)) atTop (𝓝 0) := by
  have ha := slope_limit z P.a (ne_of_lt hz.1)
  simp [signK,not_lt_of_ge hz.1.le] at ha
  have hh := (tendsto_const_nhds (x:=-P.s)).sub ((A_limit P hz).mul ha)
  change Tendsto (fun n=>B P z (eps n)) atTop (𝓝 (-P.s-P.s*(-1))) at hh
  rwa [show -P.s-P.s*(-1)=0 by ring] at hh

theorem approx_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b) (t : ℝ) :
    Tendsto (fun n=>approx P z (eps n) t) atTop (𝓝 (P.s*|t-z|)) := by
  have hh := ((A_limit P hz).mul (raw_limit z t)).add ((B_limit P hz).mul (tendsto_const_nhds (x:=t)))
  simpa [approx] using hh

theorem approxSlope_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b)
    {t : ℝ} (htz : t≠z) :
    Tendsto (fun n=>approxSlope P z (eps n) t) atTop (𝓝 (P.s*signK t z)) := by
  have hh := ((A_limit P hz).mul (slope_limit z t htz)).add (B_limit P hz)
  simpa [approxSlope] using hh

theorem raw_bound (z : ℝ) {ε : ℝ} (hε : 0≤ε) (t : ℝ) : raw z ε t≤|t-z|+ε := by
  have hn : 0≤raw z ε t := Real.sqrt_nonneg _
  have hh := raw_sq z ε t
  have hj := sq_abs (t-z)
  apply (sq_le_sq₀ hn (add_nonneg (abs_nonneg _) hε)).mp
  nlinarith [mul_nonneg (abs_nonneg (t-z)) hε]

theorem approx_integral_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t∂μ,t∈I P) :
    Tendsto (fun n=>∫ t,approx P z (eps n) t ∂μ) atTop (𝓝 (∫ t,P.s*|t-z| ∂μ)) := by
  let bound := (P.s+1)*(ell P+1)+(|P.a|+|P.b|+1)
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>bound)
  · exact Eventually.of_forall fun n=>((approx_admissible P z (eps_pos n)).2.continuousOn
      |> carried_continuous_integrable P.hab.le hμ).aestronglyMeasurable
  · have hA := (A_limit P hz).eventually (gt_mem_nhds (lt_add_one P.s))
    have hB := ((continuous_abs.continuousAt.tendsto).comp (B_limit P hz)).eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))
    filter_upwards [hA,hB] with n hn hnB
    filter_upwards [hμ] with t ht
    have ha := (A_pos P z (eps_pos n))
    have hraw := raw_bound z (eps_pos n).le t
    have ht' : |t|≤|P.a|+|P.b|+1 := by
      change t∈Icc P.a P.b at ht
      exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le P.a,abs_nonneg P.b], by linarith [ht.2,le_abs_self P.b,abs_nonneg P.a]⟩
    rw [Real.norm_eq_abs]
    unfold approx bound
    calc
      |A P z (eps n)*raw z (eps n) t+B P z (eps n)*t| ≤
          A P z (eps n)*raw z (eps n) t+|B P z (eps n)| * |t| := by
        simpa [abs_mul,abs_of_pos ha,abs_of_pos (raw_pos z (eps_pos n) t)] using abs_add_le (A P z (eps n)*raw z (eps n) t) (B P z (eps n)*t)
      _ ≤ (P.s+1)*(ell P+1)+(|P.a|+|P.b|+1) := by
        apply add_le_add
        · apply mul_le_mul hn.le _ (Real.sqrt_nonneg _) (by linarith [P.hs])
          exact hraw.trans (add_le_add (abs_le_ell P ht (Ioo_subset_Icc_self hz)) (eps_le_one n))
        · exact (mul_le_mul_of_nonneg_right hnB.le (abs_nonneg _)).trans (by simpa using ht')
  · exact integrable_const _
  · exact ae_of_all _ (approx_limit P hz)

theorem approx_D_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b) :
    Tendsto (fun n=>D P (approx P z (eps n))) atTop (𝓝 (H P z)) := by
  have hν := approx_integral_limit P hz (I_carried P)
  have hl := approx_integral_limit P hz (lam_carried P)
  have h := hν.sub ((tendsto_const_nhds (x:=M P/ell P)).mul hl)
  unfold H
  rw [integral_const_mul,integral_const_mul,abs_average P (Ioo_subset_Icc_self hz)] at h
  change Tendsto (fun n=>D P (approx P z (eps n))) atTop _ at h
  have he : P.s*(∫ t,|t-z| ∂P.ν) - M P/ell P*(P.s*(ell P*hfun P z)) =
      P.s*((∫ t,|t-z| ∂P.ν)-M P*hfun P z) := by
    field_simp [ne_of_gt (ell_pos P)]
  rwa [he] at h

theorem approx_U_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b)
    (hν : P.ν {z}=0) :
    Tendsto (fun n=>U P (approx P z (eps n))) atTop
      (𝓝 (P.s*(∫ t,(t-mid P)*signK t z ∂P.ν))) := by
  have he (n : ℕ) : U P (approx P z (eps n)) =
      ∫ t,(t-mid P)*approxSlope P z (eps n) t ∂P.ν := by
    unfold U
    exact carried_integral_congr (I_carried P) fun t ht=>by
      rw [(approx_deriv P z (eps_pos n) t).hasDerivWithinAt.derivWithin (I_unique P t ht)]
  simp_rw [he]
  have hh : Tendsto (fun n=>∫ t,(t-mid P)*approxSlope P z (eps n) t ∂P.ν) atTop
    (𝓝 (∫ t,P.s*((t-mid P)*signK t z) ∂P.ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>ell P/2*P.s)
    · intro n
      have hh : Continuous (fun t=> (t-mid P)*approxSlope P z (eps n) t) := by
        unfold approxSlope slope raw
        exact (continuous_id.sub continuous_const).mul
          ((continuous_const.mul ((continuous_id.sub continuous_const).div (by unfold raw; fun_prop) (fun t=>ne_of_gt (raw_pos z (eps_pos n) t)))).add continuous_const)
      exact hh.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [I_carried P] with t ht
      have hmn := (approx_admissible P z (eps_pos n)).1
      have hbounds := clippedDeriv_bounds P _ hmn t
      rw [clippedDeriv_eq P _ ht,(approx_deriv P z (eps_pos n) t).hasDerivWithinAt.derivWithin (I_unique P t ht)] at hbounds
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (mid_abs_le P ht) (abs_le.mpr hbounds) (abs_nonneg _) (div_nonneg (ell_pos P).le (by norm_num))
    · have hne : ∀ᵐ t∂P.ν,t≠z := by rw [ae_iff]; simpa using hν
      filter_upwards [hne] with t ht
      have hlim := (tendsto_const_nhds (x:=t-mid P)).mul (approxSlope_limit P hz ht)
      have he : (t-mid P)*(P.s*signK t z)=P.s*((t-mid P)*signK t z) := by ring
      rwa [he] at hlim
  simpa only [integral_const_mul] using hh

theorem approx_surplus_limit (P : Data) {z : ℝ} (hz : z∈Ioo P.a P.b)
    (hν : P.ν {z}=0) :
    Tendsto (fun n=> U P (approx P z (eps n))-D P (approx P z (eps n))) atTop (𝓝 (P.s*G P z)) := by
  have hh := (approx_U_limit P hz hν).sub (approx_D_limit P hz)
  have he : G P z = (∫ t,(t-mid P)*signK t z ∂P.ν)-(∫ t,|t-z| ∂P.ν)+M P*hfun P z := by
    rw [← upperK_integral P hν]
    -- Expand the three integrals of the bounded kernel.
    have hi : Integrable (fun t=>(t-mid P)*signK t z) P.ν := by
      refine Integrable.of_bound ((measurable_id.sub measurable_const).mul (by unfold signK; exact measurable_const.ite measurableSet_Ioi measurable_const)).aestronglyMeasurable (ell P/2) ?_
      filter_upwards [I_carried P] with t ht
      simpa [Real.norm_eq_abs,abs_mul,signK_abs] using mid_abs_le P ht
    have hj : Integrable (fun t=>|t-z|) P.ν :=
      carried_continuous_integrable P.hab.le (I_carried P) (by fun_prop)
    unfold upperK M
    rw [← integral_const_mass (μ:=P.ν) (hfun P z),← integral_sub hi hj]
    simpa only [Pi.sub_apply] using (integral_add (hi.sub hj) (integrable_const (hfun P z)))
  rw [he]
  unfold H at hh
  have he' : P.s*(∫ t,(t-mid P)*signK t z ∂P.ν)-P.s*((∫ t,|t-z| ∂P.ν)-M P*hfun P z) =
      P.s*((∫ t,(t-mid P)*signK t z ∂P.ν)-(∫ t,|t-z| ∂P.ν)+M P*hfun P z) := by ring
  rwa [he'] at hh

#print axioms approx_admissible
#print axioms approx_D_limit
#print axioms approx_surplus_limit
end KDC
