import Square
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSimpArgs false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Finite weighted Dirac measure, on any measurable state space. -/
def atomicMeasure {I : Type} {α : Type*} [MeasurableSpace α]
    (v : I → α) (w : I → ℝ) : Measure α :=
  Measure.sum (fun i : I => ENNReal.ofReal (w i) • Measure.dirac (v i))

variable {I : Type} [Fintype I] {α : Type*} [MeasurableSpace α]
theorem atomicMeasure_apply (v : I → α) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {E : Set α} (hE : MeasurableSet E) :
    atomicMeasure v w E = ENNReal.ofReal (∑ i, if v i ∈ E then w i else 0) := by
  classical
  rw [atomicMeasure, Measure.sum_apply _ hE, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> simp [hw])]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hE]
  by_cases h : v i ∈ E <;> simp [indicator_apply,h]

theorem atomicMeasure_probability (v : I → α) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    IsProbabilityMeasure (atomicMeasure v w) := by
  rw [isProbabilityMeasure_iff, atomicMeasure_apply v w hw MeasurableSet.univ]
  simp [hs]

theorem atomicMeasure_map {β : Type*} [MeasurableSpace β]
    (v : I → α) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : α → β) (hf : Measurable f) :
    Measure.map f (atomicMeasure v w) = atomicMeasure (f ∘ v) w := by
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hf hE, atomicMeasure_apply _ _ hw (hE.preimage hf),
    atomicMeasure_apply _ _ hw hE]
  rfl

theorem atomicMeasure_ae (v : I → α) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {f : α → Prop} (hm : MeasurableSet {a | f a})
    (hf : ∀ i, 0 < w i → f (v i)) :
    ∀ᵐ a ∂atomicMeasure v w, f a := by
  classical
  have hm' : MeasurableSet {a | ¬ f a} := hm.compl
  rw [ae_iff, atomicMeasure_apply v w hw hm']
  apply ENNReal.ofReal_eq_zero.mpr
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : f (v i)
  · simp [h]
  · have hzero : w i = 0 := by
      by_contra hn
      exact h (hf i (lt_of_le_of_ne (hw i) (Ne.symm hn)))
    simp [h,hzero]

theorem atomicMeasure_le (v : I → α) (w w' : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ w' i) :
    atomicMeasure v w ≤ atomicMeasure v w' := by
  rw [Measure.le_iff]
  intro E hE
  rw [atomicMeasure_apply v w hw hE, atomicMeasure_apply v w' (fun i => (hw i).trans (hw' i)) hE]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  split <;> simp [hw']

theorem atomicMeasure_integral [MeasurableSingletonClass α] (v : I → α) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : α → ℝ) :
    (∫ a, f a ∂atomicMeasure v w) = ∑ i, w i * f (v i) := by
  unfold atomicMeasure
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul, ENNReal.toReal_ofReal (hw i)]

theorem atomicMeasure_integrable [MeasurableSingletonClass α] (v : I → α)
    (w : I → ℝ) (f : α → ℝ) : Integrable f (atomicMeasure v w) := by
  unfold atomicMeasure
  apply integrable_sum_measure
  · intro i
    exact (integrable_dirac (by simp : ‖f (v i)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  · exact Summable.of_finite

theorem atomicLaw_eq_atomicMeasure (v : I → ℝ) (w : I → ℝ) :
    atomicLaw v w = atomicMeasure v w := rfl

theorem atomicLaw_apply (v : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {E : Set ℝ} (hE : MeasurableSet E) :
    atomicLaw v w E = ENNReal.ofReal (∑ i, if v i ∈ E then w i else 0) :=
  atomicMeasure_apply v w hw hE

theorem atomicLaw_singleton (v : I → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : Function.Injective v) (i : I) : (atomicLaw v w).real {v i} = w i := by
  classical
  rw [measureReal_def, atomicLaw_apply v w hw (measurableSet_singleton _)]
  simp [hi.eq_iff, ENNReal.toReal_ofReal (hw i)]

def HalfMix (μ ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2 : ℝ) • μ + ENNReal.ofReal (1/2 : ℝ) • ν

theorem theta_weights_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ i : Fin 2, 0 ≤ (![thetaNeg x, thetaPos x] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact theta_neg_nonneg hx
  · exact (theta_pos_pos hx).le

theorem theta_probability {x : ℝ} (hx : 0 ≤ x) :
    IsProbabilityMeasure (theta x) := by
  apply atomicMeasure_probability _ _ (theta_weights_nonneg hx)
  simpa [Fin.sum_univ_two] using theta_sum hx

theorem mix_weights_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ i, 0 ≤ fullW x y i :=
  fun i => (shadowW_bounds hx hy zero_le_one le_rfl i).1

theorem mix_probability {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsProbabilityMeasure (mixLaw x y) :=
  atomicMeasure_probability _ _ (mix_weights_nonneg hx hy) (shadowW_sum hx hy)

theorem mixLaw_halfMix {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mixLaw x y = HalfMix (theta x) (theta y) := by
  classical
  apply Measure.ext
  intro E hE
  unfold mixLaw HalfMix theta
  rw [atomicLaw_apply _ _ (mix_weights_nonneg hx hy) hE, Measure.add_apply,
      Measure.smul_apply, Measure.smul_apply,
      atomicLaw_apply _ _ (theta_weights_nonneg hx) hE,
      atomicLaw_apply _ _ (theta_weights_nonneg hy) hE]
  simp only [smul_eq_mul]
  have nx : 0 ≤ ∑ i : Fin 2, if (![(-1),x] : Fin 2 → ℝ) i ∈ E
      then (![thetaNeg x,thetaPos x] : Fin 2 → ℝ) i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [theta_weights_nonneg hx]
  have ny : 0 ≤ ∑ i : Fin 2, if (![(-1),y] : Fin 2 → ℝ) i ∈ E
      then (![thetaNeg y,thetaPos y] : Fin 2 → ℝ) i else 0 :=
    Finset.sum_nonneg fun i _ => by split <;> simp [theta_weights_nonneg hy]
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) nx) (mul_nonneg (by norm_num) ny)]
  congr 1
  norm_num [Fin.sum_univ_two, Fin.sum_univ_three, mixVal, fullW, shadowW, qlow, qhigh]
  by_cases hn : (-1 : ℝ) ∈ E <;> by_cases hxx : x ∈ E <;> by_cases hyy : y ∈ E <;>
    simp [hn,hxx,hyy] <;> ring

/-- A coupling realizing an explicit essential supremum bound on the
transport distance. This in particular bounds Wasserstein W_infty. -/
def HasCouplingBoundInf (μ ν : Measure ℝ) (D : ℝ) : Prop :=
  ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧
    Measure.map Prod.fst γ = μ ∧ Measure.map Prod.snd γ = ν ∧
    ∀ᵐ a ∂γ, |a.1-a.2| ≤ D

/-- A coupling with integrable distance and expected distance at most D.
This in particular bounds Wasserstein W_1. -/
def HasCouplingBoundOne (μ ν : Measure ℝ) (D : ℝ) : Prop :=
  ∃ γ : Measure (ℝ × ℝ), IsProbabilityMeasure γ ∧
    Measure.map Prod.fst γ = μ ∧ Measure.map Prod.snd γ = ν ∧
    Integrable (fun a : ℝ × ℝ => |a.1-a.2|) γ ∧
    (∫ a, |a.1-a.2| ∂γ) ≤ D

/-- The nondecreasing stochastic order in the distribution-function sense. -/
def StochasticOrder (μ ν : Measure ℝ) : Prop := ∀ c : ℝ, ν (Iic c) ≤ μ (Iic c)

theorem atomicLaw_stochastic {v u : I → ℝ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, 0 < w i → v i ≤ u i) :
    StochasticOrder (atomicLaw v w) (atomicLaw u w) := by
  intro c
  rw [atomicLaw_apply _ _ hw measurableSet_Iic, atomicLaw_apply _ _ hw measurableSet_Iic]
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i _
  by_cases hpos : 0 < w i
  · by_cases hu : u i ≤ c
    · have hv := (h i hpos).trans hu
      simp [hu,hv]
    · simp [hu]
      split <;> simp [hw]
  · have hz : w i = 0 := by linarith [hw i]
    simp [hz]

theorem atomicLaw_inf_plan {u v : I → ℝ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {D : ℝ} (hD : ∀ i, 0 < w i → |u i-v i| ≤ D) :
    HasCouplingBoundInf (atomicLaw u w) (atomicLaw v w) D := by
  let f : I → ℝ × ℝ := fun i => (u i,v i)
  refine ⟨atomicMeasure f w, atomicMeasure_probability _ _ hw hs, ?_, ?_, ?_⟩
  · exact atomicMeasure_map f w hw Prod.fst measurable_fst
  · exact atomicMeasure_map f w hw Prod.snd measurable_snd
  · apply atomicMeasure_ae f w hw
    · exact measurableSet_le ((continuous_fst.sub continuous_snd).abs.measurable) measurable_const
    · exact hD

theorem atomicLaw_one_plan {u v : I → ℝ} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) {D : ℝ} (hD : ∑ i, w i * |u i-v i| ≤ D) :
    HasCouplingBoundOne (atomicLaw u w) (atomicLaw v w) D := by
  let f : I → ℝ × ℝ := fun i => (u i,v i)
  refine ⟨atomicMeasure f w, atomicMeasure_probability _ _ hw hs, ?_, ?_, ?_, ?_⟩
  · exact atomicMeasure_map f w hw Prod.fst measurable_fst
  · exact atomicMeasure_map f w hw Prod.snd measurable_snd
  · exact atomicMeasure_integrable f w _
  · rw [atomicMeasure_integral f w hw]
    exact hD

theorem square_stochastic {s t s' t' : ℝ} (hs : UnitInterval s) (ht : UnitInterval t)
    (hs' : UnitInterval s') (ht' : UnitInterval t') (hss : s ≤ s') (htt : t ≤ t') :
    StochasticOrder (TwoLaw (lower s t) (upper s t)) (TwoLaw (lower s' t') (upper s' t')) := by
  apply atomicLaw_stochastic _ (fun _ => by norm_num)
  intro i _
  fin_cases i
  · exact square_lower_mono hs ht hs' ht' hss htt
  · exact square_upper_mono hs ht hs' ht' hss htt

theorem stochastic_square_coupling {s t s' t' : ℝ} (hs : UnitInterval s) (ht : UnitInterval t)
    (hs' : UnitInterval s') (ht' : UnitInterval t') :
    HasCouplingBoundInf (TwoLaw (lower s t) (upper s t)) (TwoLaw (lower s' t') (upper s' t'))
      (2*(|s-s'|+|t-t'|)) := by
  apply atomicLaw_inf_plan _ (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two])
  intro i _
  fin_cases i
  · exact square_lower_lipschitz hs ht hs' ht'
  · exact square_upper_lipschitz hs ht hs' ht'

/-- The centered two-point-law coupling with three possible paired atoms;
the middle weight is the additional negative mass in theta_y. -/
def thetaPlanU (x : ℝ) : Fin 3 → ℝ := ![-1,x,x]
def thetaPlanV (y : ℝ) : Fin 3 → ℝ := ![-1,-1,y]
def thetaPlanW (x y : ℝ) : Fin 3 → ℝ :=
  ![thetaNeg x, thetaPos x-thetaPos y, thetaPos y]

theorem thetaPlanW_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ i, 0 ≤ thetaPlanW x y i := by
  intro i
  fin_cases i
  · exact theta_neg_nonneg hx
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith)
        (show 1+x ≤ 1+y by linarith))
  · exact (theta_pos_pos (hx.trans hxy)).le

theorem thetaPlanW_sum {x y : ℝ} (hx : 0 ≤ x) :
    ∑ i, thetaPlanW x y i = 1 := by
  simp [thetaPlanW, Fin.sum_univ_three]
  linarith [theta_sum hx]

theorem thetaPlan_left {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    atomicLaw (thetaPlanU x) (thetaPlanW x y) = theta x := by
  classical
  apply Measure.ext
  intro E hE
  unfold theta
  rw [atomicLaw_apply _ _ (thetaPlanW_nonneg hx hxy) hE,
      atomicLaw_apply _ _ (theta_weights_nonneg hx) hE]
  congr 1
  simp [thetaPlanU, thetaPlanW, Fin.sum_univ_three, Fin.sum_univ_two]
  by_cases hn : (-1 : ℝ) ∈ E <;> by_cases hp : x ∈ E <;> simp [hn,hp] <;> ring

theorem thetaPlan_right {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    atomicLaw (thetaPlanV y) (thetaPlanW x y) = theta y := by
  classical
  have hy := hx.trans hxy
  apply Measure.ext
  intro E hE
  unfold theta
  rw [atomicLaw_apply _ _ (thetaPlanW_nonneg hx hxy) hE,
    atomicLaw_apply _ _ (theta_weights_nonneg hy) hE]
  congr 1
  simp [thetaPlanV, thetaPlanW, Fin.sum_univ_three, Fin.sum_univ_two]
  by_cases hn : (-1 : ℝ) ∈ E <;> by_cases hp : y ∈ E <;>
    simp [hn,hp] <;> linarith [theta_sum hx, theta_sum hy]

theorem thetaPlan_cost {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ i, thetaPlanW x y i * |thetaPlanU x i-thetaPlanV y i| ≤ 2*(y-x) := by
  have hy := hx.trans hxy
  simp [thetaPlanW, thetaPlanU, thetaPlanV, Fin.sum_univ_three,
    abs_of_nonneg (show 0 ≤ x+1 by linarith),
    abs_of_nonpos (sub_nonpos.mpr hxy)]
  have heq : (thetaPos x-thetaPos y)*(x+1)+thetaPos y*(y-x) = 2*(y-x)/(1+y) := by
    unfold thetaPos
    field_simp
    ring
  rw [heq]
  apply (div_le_iff₀ (show 0 < 1+y by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hy]

theorem theta_coupling_ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    HasCouplingBoundOne (theta x) (theta y) (2*(y-x)) := by
  rw [← thetaPlan_left hx hxy, ← thetaPlan_right hx hxy]
  exact atomicLaw_one_plan _ (thetaPlanW_nonneg hx hxy) (thetaPlanW_sum hx) (thetaPlan_cost hx hxy)

theorem theta_coupling {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasCouplingBoundOne (theta x) (theta y) (2*|x-y|) := by
  by_cases hxy : x ≤ y
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact theta_coupling_ordered hx hxy
  · have hyx : y ≤ x := le_of_lt (lt_of_not_ge hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    rw [← thetaPlan_right hy hyx, ← thetaPlan_left hy hyx]
    apply atomicLaw_one_plan _ (thetaPlanW_nonneg hy hyx) (thetaPlanW_sum hy)
    simpa only [abs_sub_comm (thetaPlanV x _) (thetaPlanU y _)] using thetaPlan_cost hy hyx

theorem couplingOne_halfMix {μ ν μ' ν' : Measure ℝ} {D E : ℝ}
    (h1 : HasCouplingBoundOne μ μ' D) (h2 : HasCouplingBoundOne ν ν' E) :
    HasCouplingBoundOne (HalfMix μ ν) (HalfMix μ' ν') ((D+E)/2) := by
  rcases h1 with ⟨γ,hγ,hl,hr,hi,hD⟩
  rcases h2 with ⟨δ,hδ,hl',hr',hi',hE⟩
  let c : ENNReal := ENNReal.ofReal (1/2 : ℝ)
  letI : IsProbabilityMeasure γ := hγ
  letI : IsProbabilityMeasure δ := hδ
  refine ⟨c • γ + c • δ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isProbabilityMeasure_iff, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    simp only [c, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, hl, hl']
    rfl
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, hr, hr']
    rfl
  · exact (hi.smul_measure ENNReal.ofReal_ne_top).add_measure (hi'.smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
        (hi'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
    simp [c, smul_eq_mul, ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1/2 by norm_num)]
    linarith

def DCSquare (s t : ℝ) : Measure ℝ := mixLaw s (1+3*t)

theorem dc_square_coupling {s t s' t' : ℝ} (hs : UnitInterval s) (ht : UnitInterval t)
    (hs' : UnitInterval s') (ht' : UnitInterval t') :
    HasCouplingBoundOne (DCSquare s t) (DCSquare s' t') (|s-s'|+3*|t-t'|) := by
  have hn : 0 ≤ 1+3*t := by linarith [ht.1]
  have hn' : 0 ≤ 1+3*t' := by linarith [ht'.1]
  unfold DCSquare
  rw [mixLaw_halfMix hs.1 hn, mixLaw_halfMix hs'.1 hn']
  have h := couplingOne_halfMix (theta_coupling hs.1 hs'.1) (theta_coupling hn hn')
  have heq : (2*|s-s'|+2*|(1+3*t)-(1+3*t')|)/2 = |s-s'|+3*|t-t'| := by
    have e : (1+3*t)-(1+3*t')=3*(t-t') := by ring
    rw [e, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
    ring
  rwa [heq] at h

/-- Diatomic-order square extension: for all comparable parameters and
all quantiles, the certified shadow intervals are nested. -/
theorem dc_square_order {s t s' t' : ℝ} (hs : UnitInterval s) (ht : UnitInterval t)
    (hs' : UnitInterval s') (ht' : UnitInterval t') (hss : s ≤ s') (htt : t ≤ t') :
    (∀ q : ℝ, 0 < q → q ≤ 1 →
       ShadowCertificate s (1+3*t) q (shadowW s (1+3*t) q)
         (qLower s (1+3*t) q) (qUpper s (1+3*t) q) ∧
       ShadowCertificate s' (1+3*t') q (shadowW s' (1+3*t') q)
         (qLower s' (1+3*t') q) (qUpper s' (1+3*t') q)) ∧
    (∀ q : ℝ, qLower s' (1+3*t') q ≤ qLower s (1+3*t) q ∧
       qUpper s (1+3*t) q ≤ qUpper s' (1+3*t') q) := by
  have hxy : s ≤ 1+3*t := by linarith [hs.2,ht.1]
  have hxy' : s' ≤ 1+3*t' := by linarith [hs'.2,ht'.1]
  exact ⟨fun q hq hq' => ⟨shadowW_certificate hs.1 hxy hq hq',
    shadowW_certificate hs'.1 hxy' hq hq'⟩,
    fun q => q_interval_nested hs.1 hxy hss (by linarith)⟩

#print axioms stochastic_square_coupling
#print axioms dc_square_coupling
#print axioms dc_square_order
end
end JuilletDiamond

