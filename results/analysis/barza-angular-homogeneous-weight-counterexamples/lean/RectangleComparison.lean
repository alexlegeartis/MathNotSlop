import Counterexamples
import HomogeneousIntegral
import Quasi
import Kernel
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

abbrev positiveLine : Measure ℝ := volume.restrict (Ioi 0)
def minKernel (s z:ℝ) : ℝ := min 1 (z/s)

/-- Explicit external input: Sinnamon (2002), Proposition 2.8, p. 10 of the
accessible author manuscript, specialization p=1, q=r, α=0, β=1.
The prior states A≤C≤2A for the cone Ω₀,₁, tested by min(1,z/s).
The Lebesgue measurable functions are represented by AEMeasurable here. -/
def SinnamonPrior : Prop :=
  ∀ (r:ℝ) (B:ℝ≥0∞) (W V:ℝ→ℝ), 1≤r → B≠∞ →
    AEMeasurable W positiveLine → AEMeasurable V positiveLine →
    (∀ z>0,0≤W z) → (∀ z>0,0≤V z) →
    (∀ s>0,(weightedLine W (minKernel s) r)^(1/r)≤B*weightedLine V (minKernel s) 1) →
    ∀ h:ℝ→ℝ,AEMeasurable h positiveLine → (∀ z>0,0≤h z) →
      MonotoneOn h (Ioi 0) → AntitoneOn (fun z=>h z/z) (Ioi 0) →
      (weightedLine W h r)^(1/r)≤(2*B)*weightedLine V h 1

lemma transformed_aemeasurable {w:Point→ℝ} (hw:Measurable w) (a b:ℝ) :
    AEMeasurable (transformed w a b) positiveLine := by
  let f:ℝ→ℝ := fun z=>w (1,Real.exp (Real.log z*(-1/b)))/(a*b)*Real.exp (Real.log z*(-1/b-1))
  have he:Measurable f := ((hw.comp (measurable_const.prodMk (Real.measurable_exp.comp (Real.measurable_log.mul_const _)))).div_const _).mul
    (Real.measurable_exp.comp (Real.measurable_log.mul_const _))
  apply he.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioi] with z hz
  dsimp [f,transformed]
  rw [Real.rpow_def_of_pos hz,Real.rpow_def_of_pos hz]

lemma transformed_nonneg {w:Point→ℝ} (hw:Weight w) {a b z:ℝ} (ha:0<a) (hb:0<b) (hz:0<z) :
    0≤transformed w a b z := by
  unfold transformed
  exact mul_nonneg (div_nonneg (hw.2.1 (1,z^(-1/b)) ⟨by norm_num,Real.rpow_pos_of_pos hz _⟩).le (mul_pos ha hb).le) (Real.rpow_nonneg hz.le _)

lemma profile_quasi {D:Set Point} (hD:BoundedDomain D) {b:ℝ} (hb:0<b) :
    MonotoneOn (poweredProfile D b) (Ioi 0) ∧ AntitoneOn (fun z=>poweredProfile D b z/z) (Ioi 0) :=
  radial_quasi hb (fun t ht=>(rho_pos hD ht).le) (rho_anti hD) (rho_mul_mono hD)

lemma profile_nonneg {D:Set Point} (hD:BoundedDomain D) (b:ℝ) {z:ℝ} (hz:0<z) : 0≤poweredProfile D b z :=
  Real.rpow_nonneg (rho_pos hD (Real.rpow_pos_of_pos hz _)).le _

lemma Weight.mass_nonzero {w:Point→ℝ} (hw:Weight w) {D:Set Point} (hD:BoundedDomain D) : mass w D≠0 := by
  intro h
  have hz:= (setLIntegral_eq_zero_iff hD.1 hw.1.ennreal_ofReal).mp h
  apply hD.2.2.2.2
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hz] with z hz'
  intro hmem
  exact (ENNReal.ofReal_pos.mpr (hw.2.1 z (hD.2.1 hmem))).ne' (hz' hmem)

lemma ratio_ennreal {u v:Point→ℝ} (hu:Weight u) (hv:Weight v) {p q:ℝ} (hp:0<p) (hq:0<q)
    {D:Set Point} (hD:BoundedDomain D) :
    ENNReal.ofReal (domainRatio u v p q D) = (mass u D)^(1/q)/(mass v D)^(1/p) := by
  have huf:=mass_finite_of_square hu.2.2 hD
  have hvf:=mass_finite_of_square hv.2.2 hD
  have hvp:=ENNReal.toReal_pos (hv.mass_nonzero hD) hvf
  unfold domainRatio
  rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hvp _),←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hq.le),
    ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hp.le),ENNReal.ofReal_toReal huf,ENNReal.ofReal_toReal hvf]

lemma ratio_to_p {u v:Point→ℝ} (hu:Weight u) (hv:Weight v) {p q:ℝ} (hp:0<p) (hq:0<q)
    {D:Set Point} (hD:BoundedDomain D) : (ENNReal.ofReal (domainRatio u v p q D))^p =
      (mass u D)^(1/(q/p))/mass v D := by
  rw [ratio_ennreal hu hv hp hq hD,ENNReal.div_rpow_of_nonneg _ _ hp.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one,show 1/q*p=1/(q/p) by field_simp [hp.ne',hq.ne']]

lemma kernel_mass {w:Point→ℝ} (hw:Weight w) {a b s:ℝ} (ha:0<a) (hb:0<b) (hs:0<s) (hh:Homogeneous w (a-2)) :
    weightedLine (transformed w a b) (minKernel s) (a/b) = mass w (rectangle 1 (s^(-1/b))) := by
  have hD:=rectangle_domain zero_lt_one (Real.rpow_pos_of_pos hs (-1/b))
  rw [mass_transformed hD ha hb hh hw.1 (fun z hz=>(hw.2.1 z hz).le)]
  unfold weightedLine
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro z hz
  dsimp only
  rw [poweredProfile,rho_rectangle zero_lt_one (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hz _),realize_kernel hb hs hz]
  rfl

/-- The nonnovel rectangle criterion, with all geometric reductions checked.
Only the earlier, explicit Sinnamon embedding theorem is a premise. -/
theorem rectangle_comparison (prior:SinnamonPrior) {u v:Point→ℝ} (hu:Weight u) (hv:Weight v)
    {a b p q:ℝ} (ha:0<a) (hb:0<b) (hp:0<p) (hpq:p≤q) (scale:a/b=q/p)
    (huh:Homogeneous u (a-2)) (hvh:Homogeneous v (b-2)) :
    A2 u v p q≤C2 u v p q ∧ C2 u v p q≤(2:ℝ≥0∞)^(1/p)*A2 u v p q := by
  refine ⟨A2_le_C2 _ _ _ _,?_⟩
  have hq:=hp.trans_le hpq
  by_cases hA:A2 u v p q=∞
  · rw [hA,ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (by norm_num) (one_div_nonneg.mpr hp.le)).ne']; exact le_top
  let B:ℝ≥0∞:=(A2 u v p q)^p
  have hB:B≠∞:=ENNReal.rpow_ne_top_of_nonneg hp.le hA
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  have hktest:∀ s>0,(weightedLine (transformed u a b) (minKernel s) (q/p))^(1/(q/p))≤B*weightedLine (transformed v b b) (minKernel s) 1 := by
    intro s hs
    let D:=rectangle 1 (s^(-1/b))
    have hD:BoundedDomain D:=rectangle_domain zero_lt_one (Real.rpow_pos_of_pos hs _)
    have hrtest:ENNReal.ofReal (domainRatio u v p q D)≤A2 u v p q := by
      unfold A2
      exact (le_iSup (fun b:Positive=>ENNReal.ofReal (domainRatio u v p q (rectangle 1 b.val))) ⟨s^(-1/b),Real.rpow_pos_of_pos hs _⟩).trans
        (le_iSup (fun a:Positive=>⨆ b:Positive,ENNReal.ofReal (domainRatio u v p q (rectangle a.val b.val))) ⟨1,zero_lt_one⟩)
    have H:=ENNReal.rpow_le_rpow hrtest hp.le
    rw [ratio_to_p hu hv hp hq hD] at H
    have H1:weightedLine (transformed u a b) (minKernel s) (q/p)=mass u D := by
      rw [←scale]; exact kernel_mass hu ha hb hs huh
    have H2:weightedLine (transformed v b b) (minKernel s) 1=mass v D := by
      simpa only [div_self hb.ne'] using kernel_mass hv hb hb hs hvh
    rw [H1,H2]
    exact (ENNReal.div_le_iff (hv.mass_nonzero hD) (mass_finite_of_square hv.2.2 hD)).mp H
  have T:=prior (q/p) B (transformed u a b) (transformed v b b) hr hB
    (transformed_aemeasurable hu.1 a b) (transformed_aemeasurable hv.1 b b)
    (fun z hz=>transformed_nonneg hu ha hb hz) (fun z hz=>transformed_nonneg hv hb hb hz) hktest
  unfold C2
  apply iSup_le
  intro D
  have hD:=D.property
  obtain ⟨hmo,han⟩:=profile_quasi hD hb
  have H:=T (poweredProfile D.val b) (aemeasurable_restrict_of_monotoneOn measurableSet_Ioi hmo)
    (fun z hz=>profile_nonneg hD b hz) hmo han
  have H1:weightedLine (transformed u a b) (poweredProfile D.val b) (q/p)=mass u D.val := by
    rw [←scale]; exact (mass_transformed hD ha hb huh hu.1 (fun z hz=>(hu.2.1 z hz).le)).symm
  have H2:weightedLine (transformed v b b) (poweredProfile D.val b) 1=mass v D.val := by
    simpa only [div_self hb.ne'] using (mass_transformed hD hb hb hvh hv.1 (fun z hz=>(hv.2.1 z hz).le)).symm
  rw [H1,H2] at H
  have R: (mass u D.val)^(1/(q/p))/mass v D.val≤2*B:=
    (ENNReal.div_le_iff (hv.mass_nonzero hD) (mass_finite_of_square hv.2.2 hD)).mpr H
  rw [←ratio_to_p hu hv hp hq hD] at R
  have he:((2:ℝ≥0∞)^(1/p)*A2 u v p q)^p = 2*B := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one]
  exact (ENNReal.rpow_le_rpow_iff hp).mp (he.symm ▸ R)
end
end Barza
