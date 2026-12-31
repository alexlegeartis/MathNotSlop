import BranchTrace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
open Set Filter Function Finset MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal Topology BigOperators Interval
namespace PB
noncomputable section

-- Counting-measure layer cake, including the integrability of the tail.
theorem tail_integral (g : ℕ→ℝ) (hg : ∀j,0≤g j) (hS : Summable g) :
    IntegrableOn (fun y : ℝ=>Measure.count.real {j | y<g j}) (Ioi 0) ∧
    (∫ y in Ioi 0,Measure.count.real {j | y<g j})=∑' j,g j := by
  let G (y : ℝ) : ℝ := Measure.count.real {j | y<g j}
  have hi : Integrable g Measure.count := integrable_count_iff.mpr (by simpa [Real.norm_eq_abs,abs_of_nonneg,hg] using hS)
  have he := lintegral_eq_lintegral_meas_lt Measure.count (Eventually.of_forall hg) hi.aemeasurable
  have hf (y : ℝ) (hy : 0<y) : Measure.count {j | y<g j}<∞ := hi.measure_gt_lt_top hy
  have hmeas : Measurable G :=
    Measurable.ennreal_toReal (Antitone.measurable (fun _ _ hst=>measure_mono (fun _ h=>lt_of_le_of_lt hst h)))
  have hI : IntegrableOn G (Ioi 0) := by
    refine ⟨hmeas.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h : (∫⁻ y in Ioi (0:ℝ),ENNReal.ofReal ‖G y‖)=(∫⁻ y in Ioi (0:ℝ),Measure.count {j | y<g j}) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [G,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,measureReal_def]
      exact ENNReal.ofReal_toReal (hf y hy).ne
    rw [h,←he]
    exact hi.lintegral_lt_top
  refine ⟨hI,?_⟩
  rw [←hi.integral_eq_integral_meas_lt (Eventually.of_forall hg),integral_countable hi]
  apply tsum_congr; intro j
  simp [measureReal_def,Measure.count_apply_finite]

theorem count_to_residue (w : ℕ→ℝ) (hw : ∀j,0≤w j) {s a d R : ℝ}
    (hs : 0<s) (ha : 0≤a) (hd : 0<d)
    (hS : ∀t,s<t→Summable (fun j=>(w j)^t))
    (hlim : Tendsto (fun t=>(t-s)*(∑' j,(w j)^t)) (𝓝[>]s) (𝓝 R))
    (hsmall : ∃ r>0,∀ ρ,0<ρ→ρ<r→
      {j | ρ<w j}.Finite ∧ a≤(1+d*({j | ρ<w j}.ncard:ℝ))*ρ^s) :
    a≤d*R/s := by
  obtain ⟨r,hr,hcount⟩:=hsmall
  have hbound (t : ℝ) (ht : s<t) :
      a*(r^t)^(1-s/t)/(1-s/t)≤r^t+d*(∑' j,(w j)^t) := by
    have htpos:=hs.trans ht
    let g (j : ℕ) := (w j)^t
    let G (y : ℝ) : ℝ := Measure.count.real {j | y<g j}
    have hI := tail_integral g (fun j=>Real.rpow_nonneg (hw j) t) (hS t ht)
    let b := r^t
    have hb : 0<b := Real.rpow_pos_of_pos hr _
    have hst : 0<1-s/t := by linarith [(div_lt_one (by positivity : 0<t)).mpr ht]
    have hiG : IntervalIntegrable G volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (hI.1.mono_set Ioc_subset_Ioi_self)
    have hiP : IntervalIntegrable (fun y : ℝ=>y^(-s/t)) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' (by rw [neg_div]; linarith : -1< -s/t)
    have hpt (y : ℝ) (hy : y∈Ioo 0 b) : a*y^(-s/t)≤1+d*G y := by
      let ρ := y^(1/t)
      have hp : 0<ρ := Real.rpow_pos_of_pos hy.1 _
      have hte : ρ^t=y := by
        unfold ρ
        rw [←Real.rpow_mul hy.1.le,one_div,mul_comm, mul_inv_cancel₀ htpos.ne',Real.rpow_one]
      have hpr : ρ<r := by
        by_contra! h
        have hle := Real.rpow_le_rpow hr.le h htpos.le
        rw [hte] at hle
        exact not_le_of_gt hy.2 hle
      obtain ⟨hf,h⟩:=hcount ρ hp hpr
      have hset : {j | y<g j}={j | ρ<w j} := by
        ext j
        simp only [mem_setOf_eq,g,←hte]
        exact Real.rpow_lt_rpow_iff hp.le (hw j) htpos
      have hcard : G y=({j | ρ<w j}.ncard:ℝ) := by
        unfold G
        rw [hset,measureReal_def,Measure.count_apply_finite _ hf]
        simp [Set.ncard_eq_toFinset_card _ hf]
      have hrpow : ρ^s=y^(s/t) := by
        unfold ρ
        rw [←Real.rpow_mul hy.1.le]
        congr 1; ring
      rw [←hcard,hrpow] at h
      have hprod := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hy.1.le (-s/t))
      rw [mul_assoc,←Real.rpow_add hy.1,show s/t + -s/t=0 by ring,Real.rpow_zero,mul_one] at hprod
      exact hprod
    have hi := intervalIntegral.integral_mono_on_of_le_Ioo hb.le (hiP.const_mul a)
      ((intervalIntegrable_const).add (hiG.const_mul d)) hpt
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by rw [neg_div]; linarith : -1< -s/t)),
      intervalIntegral.integral_add intervalIntegrable_const (hiG.const_mul d),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hi
    rw [show -s/t+1=1-s/t by ring,Real.zero_rpow hst.ne',sub_zero,sub_zero,smul_eq_mul,mul_one] at hi
    have hG := setIntegral_mono_set hI.1 (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
      (show (Ioc (0:ℝ) b : Set ℝ) ≤ᵐ[volume] Ioi 0 from Eventually.of_forall fun y hy=>hy.1)
    rw [←intervalIntegral.integral_of_le hb.le,hI.2] at hG
    change a*b^(1-s/t)/(1-s/t)≤b+d*(∑' j,(w j)^t)
    exact (by simpa [mul_div_assoc] using hi : a*b^(1-s/t)/(1-s/t)≤b+d*(∫ y in 0..b,G y)).trans
      (by gcongr)
  have hmult (t : ℝ) (ht : s<t) :
      a*t*(r^t)^(1-s/t)≤(t-s)*r^t+d*((t-s)*(∑' j,(w j)^t)) := by
    have htpos:=hs.trans ht
    have hst : 0<1-s/t := by linarith [(div_lt_one (by positivity : 0<t)).mpr ht]
    have h := mul_le_mul_of_nonneg_right (hbound t ht) (sub_nonneg.mpr ht.le)
    have he : a*t*(r^t)^(1-s/t)=a*(r^t)^(1-s/t)/(1-s/t)*(t-s) := by
      field_simp [hst.ne',htpos.ne',sub_ne_zero.mpr ht.ne']
    rw [he]
    nlinarith
  have h1 : Tendsto (fun t : ℝ=>t-s) (𝓝[>]s) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds)).sub (tendsto_const_nhds (x:=s))
  have hrpow := (Real.continuous_const_rpow hr.ne').continuousAt (x:=s)
  have h2 : Tendsto (fun t : ℝ=>(r^t)^(1-s/t)) (𝓝[>]s) (𝓝 1) := by
    have hden : ContinuousAt (fun t : ℝ=>s/t) s := (continuousAt_const.div continuousAt_id hs.ne')
    have hpow : ContinuousAt (fun t : ℝ=>(r^t)^(1-s/t)) s := by
      exact hrpow.rpow (continuousAt_const.sub hden) (Or.inl (Real.rpow_pos_of_pos hr _).ne')
    simpa [div_self hs.ne'] using hpow.tendsto.mono_left (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds)
  have hL : Tendsto (fun t : ℝ=>a*t*(r^t)^(1-s/t)) (𝓝[>]s) (𝓝 (a*s)) := by
    simpa using ((tendsto_id.mono_left (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds)).const_mul a).mul h2
  have hR : Tendsto (fun t : ℝ=>(t-s)*r^t+d*((t-s)*(∑' j,(w j)^t))) (𝓝[>]s) (𝓝 (d*R)) := by
    simpa using (h1.mul (hrpow.tendsto.mono_left (show 𝓝[>]s≤𝓝 s from nhdsWithin_le_nhds))).add (hlim.const_mul d)
  have h := le_of_tendsto_of_tendsto hL hR (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hmult t ht)
  exact (le_div_iff₀ hs).mpr h

#print axioms count_to_residue
end
end PB
