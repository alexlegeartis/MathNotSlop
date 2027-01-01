import PoissonAvg
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma poisson_bounds {n : ℕ} (hn : 2≤n) {y z:E n} (hy : y∈D n) (hz : z∈S n (1/2)) :
    0≤poisson n (1/2) y z ∧ poisson n (1/2) y z≤(2:ℝ)^n := by
  have hy' := D_norm hn hy
  have hz' := mem_S.mp hz
  have hd : (1:ℝ)/4≤‖z-y‖ := by linarith [norm_sub_norm_le z y]
  have hp : 0<‖z-y‖ := by linarith
  have hnum : 0≤((1:ℝ)/2)^2-‖y‖^2 := by nlinarith [norm_nonneg y]
  unfold poisson
  refine ⟨div_nonneg (mul_nonneg hnum (by positivity)) (pow_nonneg hp.le _),?_⟩
  have hN : n-2+2=n := by omega
  have num : (((1:ℝ)/2)^2-‖y‖^2)*(1/2)^(n-2)≤(1/2)^n := by
    calc
      _ ≤ ((1:ℝ)/2)^2*(1/2)^(n-2) := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖y‖]) (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have den := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) hd n
  calc
    _ ≤ ((1:ℝ)/2)^n / ‖z-y‖^n := div_le_div_of_nonneg_right num (pow_nonneg hp.le _)
    _ ≤ ((1:ℝ)/2)^n / (1/4)^n := div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ = _ := by rw [← div_pow]; norm_num
lemma poisson_density_bounds {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) {z:E n}
    (hz : z∈S n (1/2)) :
    0≤poissonDensity n z ∧ poissonDensity n z≤(2:ℝ)^n := by
  letI : IsProbabilityMeasure (rhoD n) := ⟨rhoD_prob p⟩
  have hcar : ∀ᵐ y ∂rhoD n,y∈D n := rhoD_carried n
  have hg : ContinuousOn (fun y=>poisson n (1/2) y z) (D n) := by
    unfold poisson
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro y hy
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro he
    have H := D_norm hn hy
    have hZ := mem_S.mp hz
    rw [sub_eq_zero.mp he] at hZ
    linarith
  have hi : IntegrableOn (fun y=>poisson n (1/2) y z) (D n) (rhoD n) :=
    hg.integrableOn_compact (D_compact n)
  unfold IntegrableOn at hi
  rw [Measure.restrict_eq_self_of_ae_mem hcar] at hi
  unfold poissonDensity
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [hcar] with y hy; exact (poisson_bounds hn hy hz).1)
  · calc
      _ ≤ ∫ _ : E n,(2:ℝ)^n ∂rhoD n := integral_mono_ae hi (integrable_const _) (by
        filter_upwards [hcar] with y hy; exact (poisson_bounds hn hy hz).2)
      _ = _ := by simp

lemma eps_pos (n : ℕ) : 0<eps n := by unfold eps; positivity
lemma eps_mul_pow (n : ℕ) : eps n*(2:ℝ)^n=1/2 := by
  unfold eps
  rw [pow_succ]
  calc
    _ = ((2:ℝ)⁻¹)^n*2^n*2⁻¹ := by ring
    _ = _ := by rw [← mul_pow]; norm_num
lemma eps_le_half (n : ℕ) : eps n≤1/2 := by
  have H := eps_mul_pow n
  have h1 : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num)
  nlinarith [eps_pos n,mul_le_mul_of_nonneg_left h1 (eps_pos n).le]
lemma sphereDensity_lower {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) {z:E n} (hz : z∈S n (1/2)) :
    1/2≤sphereDensity n z := by
  unfold sphereDensity
  have H := mul_le_mul_of_nonneg_left (poisson_density_bounds hn p hz).2 (eps_pos n).le
  rw [eps_mul_pow] at H
  linarith
lemma sphereDensity_meas {n : ℕ} (p : SurfacePrior n) : Measurable (sphereDensity n) := by
  unfold sphereDensity
  exact measurable_const.sub (measurable_const.mul (avgMeas p))
lemma sphereDensity_ae {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) :
    ∀ᵐ z ∂sigma n (1/2), 1/2≤sphereDensity n z := by
  have h : ∀ᵐ z ∂sigma n (1/2),z∈S n (1/2) := sigma_carried n _
  exact h.mono (fun z hz=>sphereDensity_lower hn p hz)

lemma density_int {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (q : PoissonPrior n) :
    Integrable (sphereDensity n) (sigma n (1/2)) ∧
    (∫ z,sphereDensity n z ∂sigma n (1/2))=1-eps n := by
  letI : IsProbabilityMeasure (sigma n (1/2)) := ⟨sigma_prob p (by norm_num)⟩
  have h := avgMass hn p q
  have hi : Integrable (fun z=>eps n*poissonDensity n z) (sigma n (1/2)) := h.1.const_mul _
  refine ⟨(integrable_const _).sub hi,?_⟩
  unfold sphereDensity
  rw [integral_sub (integrable_const _) hi,integral_const_mul,h.2,mul_one]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
lemma muZero_prob {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (q : PoissonPrior n) :
    prob (muZero n) := by
  have hi := density_int hn p q
  have hpos : 0≤ᵐ[sigma n (1/2)] sphereDensity n :=
    (sphereDensity_ae hn p).mono (fun z hz=>le_trans (by norm_num) hz)
  unfold muZero prob
  rw [Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 hpos,hi.2,Measure.smul_apply,show rhoD n univ = 1 from rhoD_prob p,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add (by linarith [eps_le_half n]) (eps_pos n).le]
  norm_num
lemma muZero_support {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) :
    (muZero n).support=Kzero n := by
  let sig := sigma n (1/2)
  let f := fun z:E n=>ENNReal.ofReal (sphereDensity n z)
  have hlo : half • sig ≤ sig.withDensity f := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [sphereDensity_ae hn p] with z hz
    exact half_ofReal ▸ ENNReal.ofReal_le_ofReal hz
  have he : (sig.withDensity f).support=sig.support := by
    apply le_antisymm
    · exact (withDensity_absolutelyContinuous _ _).support_mono
    · rw [← support_scale sig half_pos]
      exact Measure.support_mono hlo
  unfold muZero Kzero
  rw [Measure.support_add,show ((sigma n (1/2)).withDensity (fun z=>ENNReal.ofReal (sphereDensity n z))).support=
    (sigma n (1/2)).support from he,support_scale _ (ENNReal.ofReal_pos.mpr (eps_pos n))]
  exact congrArg₂ Set.union (p.support _ (std_S n (by norm_num))) (p.support _ (std_D n))
lemma muZero_smooth {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (q : PoissonPrior n) :
    SmoothSource n (muZero n) (Kzero n) := by
  refine ⟨muZero_prob hn p q,muZero_support hn p,Kzero_inside hn,?_⟩
  refine ⟨1/2,0,1/4,sphereDensity n,fun _=>eps n,(D n)ᶜ,univ,by norm_num,by norm_num,rfl,
    sep_S_D hn,(D_compact n).isClosed.isOpen_compl,(fun _ hz => Set.disjoint_left.mp (sep_S_D hn) hz),?_,
    (fun z hz=>(by norm_num : (0:ℝ)<1/2).trans_le (sphereDensity_lower hn p hz)),
    isOpen_univ,subset_univ _,contDiffOn_const,fun z hz=>eps_pos n,?_⟩
  · have H := q.smooth (1/2) (rhoD n) (D n) (by norm_num) (D_compact n)
      (fun z hz=>by rw [Metric.mem_ball,dist_zero_right]; linarith [D_norm hn hz])
      (rhoD_prob p) (rhoD_carried n)
    exact contDiffOn_const.sub (contDiffOn_const.mul H)
  · simp [muZero,rhoD,D,withDensity_const]

lemma densityMoment {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (q : PoissonPrior n)
    (v : PotentialPrior n) {x:E n} (hx : x∈S n 1) :
    Integrable (fun z=>sphereDensity n z*ker n (x-z)) (sigma n (1/2)) ∧
    (∫ z,sphereDensity n z*ker n (x-z) ∂sigma n (1/2))=
      ker n x-eps n*pot n (rhoD n) x := by
  have h := avgMoment hn p q hx
  have hs : compactInside (S n (1/2)) := ⟨S_compact _ _, S_inside (by norm_num)⟩
  have hi := v.exterior_integrable _ _ (sigma_prob p (by norm_num)) hs (sigma_carried n _) x (outside_of_sphere hs.2 hx)
  have hmul := h.1.const_mul (eps n)
  have eq : (fun z=>sphereDensity n z*ker n (x-z)) =
    fun z=>ker n (x-z)-eps n*(poissonDensity n z*ker n (x-z)) := by
    funext z; unfold sphereDensity; ring
  rw [eq]
  refine ⟨hi.sub hmul,?_⟩
  rw [integral_sub hi hmul,integral_const_mul,h.2]
  change pot n (sigma n (1/2)) x-_=_
  rw [v.shell _ (by norm_num) x (by rw [mem_S.mp hx]; norm_num)]
lemma muZero_boundary {n : ℕ} (hn : 2≤n) (p : SurfacePrior n) (q : PoissonPrior n)
    (v : PotentialPrior n) {x : E n} (hx : x∈S n 1) :
    pot n (muZero n) x=ker n x := by
  let sig := sigma n (1/2)
  let f := fun z:E n=>Real.toNNReal (sphereDensity n z)
  let g := fun z:E n=>ker n (x-z)
  have hf : Measurable f := (sphereDensity_meas p).real_toNNReal
  have h := densityMoment hn p q v hx
  have he : (fun z=>f z • g z)=ᵐ[sig] (fun z=>sphereDensity n z*ker n (x-z)) := by
    filter_upwards [sphereDensity_ae hn p] with z hz
    change (↑(Real.toNNReal (sphereDensity n z)):ℝ)*ker n (x-z)=_
    rw [Real.coe_toNNReal _ (by linarith)]
  have hi : Integrable g (sig.withDensity (fun z=>f z)) :=
    (integrable_withDensity_iff_integrable_smul hf).mpr (h.1.congr he.symm)
  have hd := v.exterior_integrable _ _ (rhoD_prob p) ⟨D_compact _,D_inside hn⟩ (rhoD_carried n) x
    (outside_of_sphere (D_inside hn) hx)
  unfold pot muZero
  change (∫ z,g z ∂(sig.withDensity (fun z=>f z)+ENNReal.ofReal (eps n)•rhoD n))=_
  rw [integral_add_measure hi (hd.smul_measure ENNReal.ofReal_ne_top),
    integral_withDensity_eq_integral_smul hf,integral_congr_ae he,
    integral_smul_measure,ENNReal.toReal_ofReal (eps_pos n).le,smul_eq_mul,h.2]
  change ker n x-eps n*pot n (rhoD n) x+eps n*pot n (rhoD n) x=ker n x
  ring
end
end Baratchart
