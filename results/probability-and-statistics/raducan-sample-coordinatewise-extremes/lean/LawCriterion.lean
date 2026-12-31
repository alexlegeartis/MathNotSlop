import MarkSample
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
variable (R : α → α → Prop)
def lawM (t : ℝ) := ∫ x, if fail μ R x ≤ t then 1/(t+atom μ x) else 0 ∂μ
def lawCut (t : ℝ) : Set (α×ℝ) := {z | fail μ R z.1 + atom μ z.1*z.2 ≤ t}
def lawK (t : ℝ) (x : α) := unif.real {u | fail μ R x+atom μ x*u ≤ t}
lemma lawCut_meas (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) (t : ℝ) :
    MeasurableSet (lawCut μ R t) :=
  measurableSet_le (((fail_meas μ R hr).comp measurable_fst).add
    (((atom_meas μ he).comp measurable_fst).mul measurable_snd)) measurable_const
lemma lawK_meas (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) (t : ℝ) :
    Measurable (lawK μ R t) :=
  (measurable_measure_prodMk_left (lawCut_meas μ R hr he t)).ennreal_toReal
lemma cutRank_eq (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) (hrefl : ∀ x,R x x) (t : ℝ) :
    H (relRank (markedMeasure μ) (markRel R) (mark_meas R hr he)) (markedMeasure μ) t =
    ∫ x, lawK μ R t x ∂μ := by
  let r := relRank (markedMeasure μ) (markRel R) (mark_meas R hr he)
  have aemark : ∀ᵐ z : α×ℝ ∂markedMeasure μ, z.2 ∈ Icc (0:ℝ) 1 :=
    (measurePreserving_snd (μ:=μ) (ν:=unif)).quasiMeasurePreserving.ae unif_ae
  have E : ({z | r.r z ≤ t}:Set (α×ℝ)) =ᵐ[markedMeasure μ] lawCut μ R t := by
    filter_upwards [aemark] with z hz
    change (r.r z ≤ t) = (fail μ R z.1+atom μ z.1*z.2≤t)
    congr 1
    exact marked_rank_formula μ R hr he hrefl z.1 hz.1 hz.2
  change (markedMeasure μ).real {z | r.r z ≤ t} = _
  rw [measureReal_congr E]
  unfold markedMeasure Measure.real
  rw [Measure.prod_apply (lawCut_meas μ R hr he t),← integral_toReal (measurable_measure_prodMk_left (lawCut_meas μ R hr he t)).aemeasurable]
  · rfl
  · exact Eventually.of_forall (fun _ => measure_lt_top _ _)

lemma unif_measure_mono_ae {s t : Set ℝ} (h : ∀ᵐ u ∂unif, u ∈ s → u∈t) :
    unif.real s ≤ unif.real t := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono_ae h

lemma lawK_upper {t : ℝ} (ht : 0<t) (x : α) :
    lawK μ R t x ≤ if fail μ R x ≤ t then 2*t/(t+atom μ x) else 0 := by
  let p := atom μ x
  let q := fail μ R x
  have hp : 0 ≤ p := atom_nonneg μ x
  have hq : 0 ≤ q := fail_nonneg μ R x
  have hden : 0 < t+p := by linarith
  change unif.real {u | q+p*u≤t} ≤ if q≤t then 2*t/(t+p) else 0
  by_cases h : q≤t
  · rw [if_pos h]
    by_cases hpt : p≤t
    · exact (measureReal_le_one (μ:=unif)).trans ((le_div_iff₀ hden).2 (by linarith))
    · have hp0 : 0<p := by linarith
      have ht' : 0≤t/p := by positivity
      have htp : t/p≤1 := (div_le_one hp0).2 (by linarith)
      have H : unif.real {u | q+p*u≤t} ≤ unif.real (Iic (t/p)) := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro u hu
        exact (le_div_iff₀ hp0).2 (by change q+p*u≤t at hu; nlinarith)
      rw [unif_le ht' htp] at H
      exact H.trans ((div_le_div_iff₀ hp0 hden).2 (by nlinarith))
  · rw [if_neg h]
    have H : unif.real {u | q+p*u≤t} ≤ unif.real ∅ := by
      apply unif_measure_mono_ae
      filter_upwards [unif_ae] with u hu hx
      change q+p*u≤t at hx
      exact False.elim (h (hx.trans' (by nlinarith [mul_nonneg hp hu.1])))
    simpa using H

lemma lawK_lower {t : ℝ} (ht : 0<t) (x : α) :
    (if fail μ R x ≤ t then t/(t+atom μ x) else 0) ≤ lawK μ R (2*t) x := by
  let p := atom μ x
  let q := fail μ R x
  have hp : 0 ≤ p := atom_nonneg μ x
  have hden : 0 < t+p := by linarith
  change (if q≤t then t/(t+p) else 0) ≤ unif.real {u | q+p*u≤2*t}
  by_cases h : q≤t
  · rw [if_pos h]
    by_cases hpt : p≤t
    · have H : unif.real (univ : Set ℝ) ≤ unif.real {u | q+p*u≤2*t} := by
        apply unif_measure_mono_ae
        filter_upwards [unif_ae] with u hu _
        change q+p*u ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hu.2 hp]
      rw [probReal_univ] at H
      exact ((div_le_one hden).2 (by linarith)).trans H
    · have hp0 : 0<p := by linarith
      have ht' : 0≤t/p := by positivity
      have htp : t/p≤1 := (div_le_one hp0).2 (by linarith)
      have H : unif.real (Iic (t/p)) ≤ unif.real {u | q+p*u≤2*t} := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro u hu
        have hh := (le_div_iff₀ hp0).1 hu
        change q+p*u≤_
        linarith [mul_comm p u]
        -- same inequality
      rw [unif_le ht' htp] at H
      exact ((div_le_div_iff₀ hden hp0).2 (by nlinarith)).trans H
  · rw [if_neg h]
    exact measureReal_nonneg

lemma lawM_int (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) {t : ℝ} (ht : 0<t) :
    Integrable (fun x => if fail μ R x≤t then 1/(t+atom μ x) else 0) μ := by
  apply bint (C:=1/t)
  · exact Measurable.ite (measurableSet_le (fail_meas μ R hr) measurable_const)
      (measurable_const.div (measurable_const.add (atom_meas μ he))) measurable_const
  · intro x; split_ifs
    · have hh : 0<t+atom μ x := by linarith [atom_nonneg μ x]
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_div_iff₀ hh ht).2 (by linarith [atom_nonneg μ x])
    · simp [ht.le]
lemma lawK_int (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α)) (t : ℝ) :
    Integrable (lawK μ R t) μ := by
  apply bint (lawK_meas μ R hr he t) (C:=1)
  intro x; rw [abs_of_nonneg (show 0≤lawK μ R t x from measureReal_nonneg)]
  exact measureReal_le_one
lemma laws_compare (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α))
    (hrefl : ∀ x,R x x) {t : ℝ} (ht : 0<t) :
    let r := relRank (markedMeasure μ) (markRel R) (mark_meas R hr he)
    H r (markedMeasure μ) t ≤ 2*t*lawM μ R t ∧
      t*lawM μ R t ≤ H r (markedMeasure μ) (2*t) := by
  dsimp
  rw [cutRank_eq μ R hr he hrefl t,cutRank_eq μ R hr he hrefl (2*t)]
  unfold lawM
  constructor
  · rw [← integral_const_mul]
    apply integral_mono (lawK_int μ R hr he t) ((lawM_int μ R hr he ht).const_mul (2*t))
    intro x; have H := lawK_upper μ R ht x
    by_cases h : fail μ R x ≤ t <;> simpa [h,div_eq_mul_inv,mul_assoc] using H
  · rw [← integral_const_mul]
    apply integral_mono ((lawM_int μ R hr he ht).const_mul t) (lawK_int μ R hr he (2*t))
    intro x; have H := lawK_lower μ R ht x
    by_cases h : fail μ R x ≤ t <;> simpa [h,div_eq_mul_inv,mul_assoc] using H

lemma positive_congr {f g : ℕ → ℝ} (h : ∀ n : ℕ, f (n+1)=g (n+1)) :
    PositiveLower f ↔ PositiveLower g := by
  constructor <;> intro H <;> obtain ⟨ε,hε,N,hN⟩ := H <;> refine ⟨ε,hε,N+1,?_⟩ <;> intro n hn
  · have Hn : n-1+1=n := by omega
    have E := h (n-1)
    rw [Hn] at E
    rw [←E]; exact hN _ (by omega)
  · have Hn : n-1+1=n := by omega
    have E := h (n-1)
    rw [Hn] at E
    rw [E]; exact hN _ (by omega)
theorem original_criterion (hr : MeasurableSet (relSet R)) (he : equalityMeas (α:=α))
    (hrefl : ∀ x,R x x) (ha : ∀ x y,R x y→R y x→x=y) :
    PositiveLower (fun n => (iid μ n).real (win R n)) ↔ PositiveSmall (lawM μ R) := by
  let r := relRank (markedMeasure μ) (markRel R) (mark_meas R hr he)
  have hM := rel_moment_bound (markedMeasure μ) (markRel R) (mark_meas R hr he) (mark_asym R ha)
  have HE : ∀ n, moment r (markedMeasure μ) (n+1) = (iid μ (n+1)).real (win R (n+1)) := by
    intro n
    rw [rel_moment_eq (markedMeasure μ) (markRel R) (mark_meas R hr he) (mark_asym R ha) n,
      marked_win_real μ R hr hrefl]
  rw [← positive_congr HE,rank_criterion r (markedMeasure μ) hM]
  constructor
  · rintro ⟨ε,hε,η,hη,h⟩
    refine ⟨ε/2,by positivity,η,hη,?_⟩
    intro t ht htη
    have H := (le_div_iff₀ ht).1 (h t ht htη)
    have H2 := (laws_compare μ R hr he hrefl ht).1
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (show 0<2*t by positivity)
    dsimp [r] at H
    nlinarith
  · rintro ⟨ε,hε,η,hη,h⟩
    refine ⟨ε/2,by positivity,2*η,by positivity,?_⟩
    intro t ht htη
    have hhalf : 0<t/2 := by positivity
    have Hε := h (t/2) hhalf (by linarith)
    have H2 := (laws_compare μ R hr he hrefl hhalf).2
    have eq : 2*(t/2)=t := by ring
    rw [eq] at H2
    apply (le_div_iff₀ ht).2
    change ε/2*t ≤ H r (markedMeasure μ) t
    dsimp [r]
    nlinarith [mul_le_mul_of_nonneg_left Hε hhalf.le]
end
end RRRZ
#print axioms RRRZ.original_criterion
