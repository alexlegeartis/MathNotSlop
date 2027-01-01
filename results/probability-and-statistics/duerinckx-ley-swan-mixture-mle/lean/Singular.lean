import Gaussian
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def extendedLocationLik {n : ℕ} (f : ℝ→ℝ≥0∞) (x : Fin (n+1)→ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∏ i, f (x i-t)
def ExtendedMaxAt (f : ℝ→ℝ≥0∞) (t : ℝ) : Prop := ∀ s, f s≤f t
theorem singular_location_maximizers {f : ℝ→ℝ≥0∞}
    (h0 : f 0=∞) (hf : ∀ x, x≠0 → 0<f x ∧ f x<∞) {n : ℕ} (x : Fin (n+1)→ℝ) (t : ℝ) :
    ExtendedMaxAt (extendedLocationLik f x) t ↔ t∈range x := by
  have ht (s : ℝ) : extendedLocationLik f x s=∞ ↔ s∈range x := by
    constructor
    · intro h
      by_contra hn
      have ht' : ∀ i : Fin (n+1), f (x i-s)≠∞ := by
        intro i
        have hne : x i-s≠0 := by intro e; exact hn ⟨i,sub_eq_zero.mp e⟩
        exact (hf _ hne).2.ne
      exact ENNReal.prod_ne_top (fun i _=>ht' i) h
    · rintro ⟨i,rfl⟩
      unfold extendedLocationLik
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),sub_self,h0,ENNReal.top_mul]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases h : x j-x i=0
      · rw [h,h0]; exact ENNReal.top_ne_zero
      · exact (hf _ h).1.ne'
  constructor
  · intro hm
    exact (ht t).mp (top_unique ((ht (x 0)).2 ⟨0,rfl⟩ ▸ hm (x 0)))
  · intro hm s
    rw [(ht t).2 hm]
    exact le_top
theorem gaussian_singular_location_maximizers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : Ω→ℝ) (hv : Measurable v) (hp : ∀ a, 0<v a)
    (hs : invMoment μ v=∞) {n : ℕ} (x : Fin (n+1)→ℝ) (t : ℝ) :
    ExtendedMaxAt (extendedLocationLik (gaussianMix μ v) x) t ↔ t∈range x :=
  singular_location_maximizers ((gaussian_mix_zero_threshold μ v hv).2 hs)
    (fun x hx=>⟨(gaussian_mix_away μ v hv hp hx).1,(gaussian_mix_away μ v hv hp hx).2.1⟩) x t

lemma gaussian_singular_unbounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : Ω→ℝ) (hv : Measurable v) (hp : ∀ a, 0<v a)
    (hs : invMoment μ v=∞) :
    ∀ M : ℝ, ∃ x≠0, gaussianMixReal μ v x>M := by
  intro M
  by_contra! h
  let x : ℕ→ℝ := fun n=>1/(n+1:ℝ)
  have hx (n : ℕ) : 0<x n := by dsimp [x]; positivity
  have hlim : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF (a : Ω) : liminf (fun n => ENNReal.ofReal (gauss (v a) (x n))) atTop =
      ENNReal.ofReal (gauss (v a) 0) := by
    apply Filter.Tendsto.liminf_eq
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((gauss_cont (v a)).continuousAt.tendsto.comp hlim))
  have hFatou := lintegral_liminf_le (μ:=μ) (u:=atTop) (f:=fun n a=>ENNReal.ofReal (gauss (v a) (x n)))
    (fun n => ((gaussian_mix_meas v hv).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal)
  simp_rw [hF] at hFatou
  change gaussianMix μ v 0 ≤ liminf (fun n=>gaussianMix μ v (x n)) atTop at hFatou
  rw [(gaussian_mix_zero_threshold μ v hv).2 hs] at hFatou
  have HB (n : ℕ) : gaussianMix μ v (x n)≤ENNReal.ofReal M := by
    rw [(gaussian_mix_away μ v hv hp (hx n).ne').2.2.1]
    exact ENNReal.ofReal_le_ofReal (h _ (hx n).ne')
  have H := liminf_le_of_frequently_le' (f:=atTop) (u:=fun n : ℕ=>gaussianMix μ v (x n)) (Filter.Frequently.of_forall HB)
  exact (ENNReal.ofReal_ne_top : ENNReal.ofReal M≠∞) (top_unique (hFatou.trans H))

/-- A singular mixture is not even power-equivalent to itself with a positive bounded
    Gaussian component added: unboundedness and the bounded added component suffice. -/
lemma no_power_after_bounded_component (f b : ℝ→ℝ) (M : ℝ)
    (hf : ∀ x≠0, 0<f x) (hb : ∀ x≠0, 0<b x) (hM : ∀ x, b x≤M) (hMp : 0<M)
    (hu : ∀ L : ℝ, ∃ x≠0, L<f x) :
    ¬ ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x≠0, (f x+b x)/2=C*(f x)^c := by
  rintro ⟨C,c,hC,hc,h⟩
  let L := Real.log (1/2:ℝ)-Real.log C
  let U := Real.log ((1+M)/2)-Real.log C
  let D := max |L| |U|
  have hbound (x : ℝ) (hx : x≠0) (h1 : 1≤f x) :
      |(c-1)*Real.log (f x)|≤D := by
    have Hratio : (f x+b x)/2/f x = C*(f x)^(c-1) := by
      rw [h x hx,div_eq_mul_inv, mul_assoc,← Real.rpow_neg_one (f x),← Real.rpow_add (hf x hx)]
      ring
    have hpos : 0<(f x+b x)/2/f x := by positivity [hf x hx,hb x hx]
    have hlow : (1/2:ℝ)≤(f x+b x)/2/f x := by
      rw [le_div_iff₀ (hf x hx)]; linarith [hb x hx]
    have hhigh : (f x+b x)/2/f x ≤ (1+M)/2 := by
      rw [div_le_iff₀ (hf x hx)]
      nlinarith [mul_nonneg hMp.le (show 0≤f x-1 by linarith),hM x]
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hlow
    have hh := Real.log_le_log hpos hhigh
    rw [Hratio,Real.log_mul hC.ne' (Real.rpow_pos_of_pos (hf x hx) _).ne',Real.log_rpow (hf x hx)] at hl hh
    rw [abs_le]
    constructor
    · have hD : -D≤L := by dsimp [D]; linarith [neg_abs_le L,le_max_left |L| |U|]
      dsimp [L] at hD
      linarith
    · have hD : U≤D := (le_abs_self U).trans (le_max_right _ _)
      dsimp [U] at hD
      linarith
  have hc1 : c=1 := by
    by_contra hne
    have hcp : 0 < |c-1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨x,hx,hx'⟩ := hu (max 1 (Real.exp ((D+1)/|c-1|)))
    have h1 : 1≤f x := (le_max_left _ _).trans hx'.le
    have hlog : (D+1)/|c-1|<Real.log (f x) := (Real.lt_log_iff_exp_lt (hf x hx)).2 ((le_max_right _ _).trans_lt hx')
    have hlogpos : 0≤Real.log (f x) := Real.log_nonneg h1
    have H := hbound x hx h1
    rw [abs_mul,abs_of_nonneg hlogpos] at H
    have H' := (div_lt_iff₀ hcp).mp hlog
    linarith
  subst c
  have E (x : ℝ) (hx : x≠0) : (2*C-1)*f x=b x := by
    have H := h x hx; rw [Real.rpow_one] at H
    linarith
  have hC' : 0<2*C-1 := by
    by_contra! hn
    have H := E 1 one_ne_zero
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (hf 1 one_ne_zero).le,hb 1 one_ne_zero]
  obtain ⟨x,hx,hx'⟩ := hu (M/(2*C-1))
  have HH := (div_lt_iff₀ hC').mp hx'
  rw [mul_comm] at HH
  linarith [E x hx,hM x]

def geomWeight (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^(n+1)
def geomLaw : Measure ℕ := Measure.sum (fun n : ℕ => geomWeight n • Measure.dirac n)
instance : IsProbabilityMeasure geomLaw := by
  constructor
  unfold geomLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp [geomWeight,Measure.smul_apply,ENNReal.tsum_geometric_add_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
lemma lintegral_geomLaw (f : ℕ→ℝ≥0∞) :
    (∫⁻ n,f n ∂geomLaw)=∑' n, geomWeight n*f n := by
  unfold geomLaw
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
def var1 (n : ℕ) : ℝ := (1/(2:ℝ)^n)^2
def var2 : ℕ→ℝ
  | 0 => 1
  | n+1 => var1 n
lemma var1_pos (n : ℕ) : 0<var1 n := by unfold var1; positivity
lemma var2_pos : ∀ n, 0<var2 n
  | 0 => zero_lt_one
  | n+1 => var1_pos n
lemma invMoment_var1 : invMoment geomLaw var1=∞ := by
  unfold invMoment
  rw [lintegral_geomLaw]
  have H (n : ℕ) : geomWeight n*ENNReal.ofReal (1/Real.sqrt (var1 n)) = (2⁻¹ : ℝ≥0∞) := by
    unfold var1 geomWeight
    rw [Real.sqrt_sq (by positivity),one_div_div,div_one,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
    norm_num
    rw [pow_succ,← ENNReal.inv_pow, mul_assoc, mul_comm (2⁻¹:ℝ≥0∞),← mul_assoc,
      ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),one_mul]
  simp_rw [H]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
lemma gauss_var2_mixture (x : ℝ) :
    gaussianMix geomLaw var2 x =
      (2⁻¹:ℝ≥0∞)*ENNReal.ofReal (normalBase x)+(2⁻¹:ℝ≥0∞)*gaussianMix geomLaw var1 x := by
  unfold gaussianMix extendedMixture
  rw [lintegral_geomLaw,lintegral_geomLaw,tsum_eq_zero_add' ENNReal.summable,← ENNReal.tsum_mul_left]
  congr 1
  · norm_num [geomWeight,var2,gauss,scaleKernel]
  · apply tsum_congr; intro n
    simp [var2,geomWeight,pow_succ,mul_assoc,mul_comm,mul_left_comm]
lemma invMoment_var2 : invMoment geomLaw var2=∞ := by
  apply (gaussian_mix_zero_threshold geomLaw var2 (measurable_of_countable _)).mp
  rw [gauss_var2_mixture,
    (gaussian_mix_zero_threshold geomLaw var1 (measurable_of_countable _)).2 invMoment_var1]
  simp
theorem nonidentifiable_singular_gaussian_pair :
    (gaussianMix geomLaw var1 0=∞) ∧ (gaussianMix geomLaw var2 0=∞) ∧
    (∀ x≠0, 0<gaussianMix geomLaw var1 x ∧ gaussianMix geomLaw var1 x<∞ ∧
      0<gaussianMix geomLaw var2 x ∧ gaussianMix geomLaw var2 x<∞) ∧
    (¬ ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ x≠0,
      gaussianMixReal geomLaw var2 x=C*(gaussianMixReal geomLaw var1 x)^c) := by
  have hv1 := measurable_of_countable var1
  have hv2 := measurable_of_countable var2
  have h1 := (gaussian_mix_zero_threshold geomLaw var1 hv1).2 invMoment_var1
  have h2 := (gaussian_mix_zero_threshold geomLaw var2 hv2).2 invMoment_var2
  refine ⟨h1,h2,?_,?_⟩
  · intro x hx
    have H1 := gaussian_mix_away geomLaw var1 hv1 var1_pos hx
    have H2 := gaussian_mix_away geomLaw var2 hv2 var2_pos hx
    exact ⟨H1.1,H1.2.1,H2.1,H2.2.1⟩
  · have hp (x : ℝ) (hx : x≠0) : 0<gaussianMixReal geomLaw var1 x := by
      have H := gaussian_mix_away geomLaw var1 hv1 var1_pos hx
      have HH := H.1
      rw [H.2.2.1,ENNReal.ofReal_pos] at HH; exact HH
    have E (x : ℝ) (hx : x≠0) :
        gaussianMixReal geomLaw var2 x=(gaussianMixReal geomLaw var1 x+normalBase x)/2 := by
      have H := gauss_var2_mixture x
      rw [(gaussian_mix_away geomLaw var1 hv1 var1_pos hx).2.2.1,
        (gaussian_mix_away geomLaw var2 hv2 var2_pos hx).2.2.1] at H
      have hg2 : 0<gaussianMixReal geomLaw var2 x := by
        have H2 := gaussian_mix_away geomLaw var2 hv2 var2_pos hx
        have HH := H2.1
        rw [H2.2.2.1,ENNReal.ofReal_pos] at HH
        exact HH
      have hh : (2⁻¹ : ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) := by
        rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]; norm_num
      rw [hh,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
        ← ENNReal.ofReal_add (by positivity [normalBase_pos x]) (by positivity [hp x hx])] at H
      have H := (ENNReal.ofReal_eq_ofReal_iff hg2.le (by positivity [normalBase_pos x,hp x hx])).mp H
      linarith
    rintro ⟨C,c,hC,hc,h⟩
    exact no_power_after_bounded_component (gaussianMixReal geomLaw var1) normalBase normalConst
      hp (fun x _=>normalBase_pos x) normalBase_le normalConst_pos
      (gaussian_singular_unbounded geomLaw var1 hv1 var1_pos invMoment_var1)
      ⟨C,c,hC,hc,fun x hx=>(E x hx).symm.trans (h x hx)⟩

#print axioms gaussian_singular_location_maximizers
#print axioms nonidentifiable_singular_gaussian_pair
end
end DLS
