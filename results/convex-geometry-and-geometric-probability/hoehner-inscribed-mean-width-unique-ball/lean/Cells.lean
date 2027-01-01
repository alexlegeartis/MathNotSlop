import Base
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
namespace Hoehner
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {N : ℕ} [NeZero N]

lemma score_ge (a : Fin N → E) (u : E) (i : Fin N) : ⟪a i,u⟫_ℝ ≤ score a u := by
  unfold score
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma score_attains (a : Fin N → E) (u : E) : ∃ i, ⟪a i,u⟫_ℝ = score a u := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image (fun i : Fin N => ⟪a i,u⟫_ℝ)) (Finset.univ_nonempty.image _))
  exact ⟨i,hi⟩

lemma score_le (a : Fin N → E) (u : E) (z : ℝ) (h : ∀ i, ⟪a i,u⟫_ℝ ≤ z) : score a u ≤ z := by
  obtain ⟨i,hi⟩ := score_attains a u
  rw [← hi]
  exact h i

lemma score_lipschitz (a : Fin N → E) {C : ℝ} (hC : ∀ i, ‖a i‖≤C) (u v:E) :
    |score a u-score a v|≤C*‖u-v‖ := by
  obtain ⟨i,hi⟩ := score_attains a u
  obtain ⟨j,hj⟩ := score_attains a v
  have h (k : Fin N) (s t : E) : ⟪a k,s⟫_ℝ-⟪a k,t⟫_ℝ ≤ C*‖s-t‖ := by
    rw [← inner_sub_right]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)))
  refine abs_le.mpr ⟨?_,?_⟩
  · have H := h j v u
    rw [norm_sub_rev] at H
    linarith [score_ge a u j]
  · have H := h i u v
    linarith [score_ge a v i]

lemma score_cont (a : Fin N → E) : Continuous (score a) := by
  let C := ∑ i, ‖a i‖
  have hC : ∀ i, ‖a i‖≤C := fun i => Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hC0 : 0≤C := Finset.sum_nonneg fun i _ => norm_nonneg _
  exact (show LipschitzWith ⟨C,hC0⟩ (score a) from LipschitzWith.of_dist_le_mul fun u v => by
    change dist (score a u) (score a v) ≤ C*dist u v
    simpa only [dist_eq_norm,Real.norm_eq_abs] using score_lipschitz a hC u v).continuous

lemma score_int (σ : Measure (U E)) [IsFiniteMeasure σ] (a : Fin N → E) :
    Integrable (fun u : U E => score a u) σ := by
  let C := ∑ i, ‖a i‖
  refine Integrable.of_bound ((score_cont a).comp continuous_subtype_val).aestronglyMeasurable C (ae_of_all _ ?_)
  intro u
  obtain ⟨i,hi⟩ := score_attains a u
  rw [← hi,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [unit_norm,mul_one]; exact Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i))

/-- The smallest index among maximizing scores. Ties are assigned to a
single cell, so no null-tie assumption is required. -/
def cell (a : Fin N → E) (i : Fin N) : Set (U E) :=
  {u | ∀ j, ⟪a j,(u:E)⟫_ℝ ≤ ⟪a i,(u:E)⟫_ℝ ∧ (j < i → ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ)}

lemma cell_score {a : Fin N → E} {i : Fin N} {u : U E} (hu : u∈cell a i) :
    ⟪a i,(u:E)⟫_ℝ = score a u :=
  le_antisymm (score_ge a u i) (score_le a u _ fun j => (hu j).1)

lemma cell_cover (a : Fin N → E) (u : U E) : ∃ i, u∈cell a i := by
  classical
  let s := Finset.univ.filter (fun i : Fin N => ⟪a i,(u:E)⟫_ℝ = score a u)
  obtain ⟨i,hi⟩ := score_attains a (u:E)
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk0 : k ∈ s := Finset.min'_mem s hs
  have hk : ⟪a k,(u:E)⟫_ℝ = score a u := (Finset.mem_filter.mp hk0).2
  refine ⟨k,fun j => ⟨?_,?_⟩⟩
  · rw [hk]; exact score_ge a u j
  · intro hj
    have H := score_ge a u j
    rw [hk]
    apply lt_of_le_of_ne H
    intro he
    exact (not_le_of_gt hj) (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

lemma cell_unique {a : Fin N → E} {i j : Fin N} {u : U E} (hi : u∈cell a i) (hj : u∈cell a j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((not_lt_of_ge (hi j).1) ((hj i).2 h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hj i).1) ((hi j).2 h))

lemma cell_meas (a : Fin N → E) (i : Fin N) : MeasurableSet (cell a i) := by
  have hc (j : Fin N) : Continuous (fun u : U E => ⟪a j,(u:E)⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  rw [show cell a i = ⋂ j : Fin N, {u : U E | ⟪a j,(u:E)⟫_ℝ ≤ ⟪a i,(u:E)⟫_ℝ ∧ (j < i → ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ)} by ext u; simp [cell]]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j < i
  · simp only [hj,true_implies]
    change MeasurableSet ({u : U E | ⟪a j,(u:E)⟫_ℝ ≤ ⟪a i,(u:E)⟫_ℝ} ∩ {u : U E | ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ})
    exact (measurableSet_le (hc j).measurable (hc i).measurable).inter (measurableSet_lt (hc j).measurable (hc i).measurable)
  · simpa only [hj,false_implies,and_true] using measurableSet_le (hc j).measurable (hc i).measurable

def strictWin (a : Fin N → E) (i : Fin N) (u : U E) : Prop :=
  ∀ j≠i, ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ

lemma strict_cell {a : Fin N → E} {i : Fin N} {u : U E} (h : strictWin a i u) : u∈cell a i := by
  intro j
  refine ⟨?_,fun hj => h j (ne_of_lt hj)⟩
  by_cases he : j=i
  · simp [he]
  · exact (h j he).le

lemma strict_open (a : Fin N → E) (i : Fin N) : IsOpen {u : U E | strictWin a i u} := by
  rw [show {u : U E | strictWin a i u} = ⋂ j : Fin N, {u : U E | j ≠ i → ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ} by ext u; simp [strictWin]]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hj : j=i
  · subst j
    have heq : {u : U E | i ≠ i → ⟪a i,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ} = Set.univ := by ext u; simp
    rw [heq]
    exact isOpen_univ
  · have heq : {u : U E | j ≠ i → ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ} = {u : U E | ⟪a j,(u:E)⟫_ℝ < ⟪a i,(u:E)⟫_ℝ} := by ext u; simp [hj]
    rw [heq]
    exact isOpen_lt (continuous_const.inner continuous_subtype_val) (continuous_const.inner continuous_subtype_val)

def moment (σ : Measure (U E)) (a : Fin N → E) (i : Fin N) : E :=
  ∫ u in cell a i, (u:E) ∂σ

def fixedScore (a b : Fin N → E) (u : U E) : ℝ :=
  ∑ i, (cell a i).indicator (fun u : U E => ⟪b i,(u:E)⟫_ℝ) u

def fixedMean (σ : Measure (U E)) (a b : Fin N → E) : ℝ := ∑ i, ⟪b i,moment σ a i⟫_ℝ

lemma fixedScore_eq {a b : Fin N → E} {i : Fin N} {u : U E} (h : u∈cell a i) : fixedScore a b u=⟪b i,(u:E)⟫_ℝ := by
  classical
  unfold fixedScore
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem h]
  · intro j _ hj
    exact Set.indicator_of_notMem (fun H => hj (cell_unique H h)) _
  · simp

lemma fixedScore_le (a b : Fin N → E) (u : U E) : fixedScore a b u ≤ score b u := by
  obtain ⟨i,h⟩ := cell_cover a u
  rw [fixedScore_eq h]
  exact score_ge b u i

lemma fixedScore_self (a : Fin N → E) (u : U E) : fixedScore a a u=score a u := by
  obtain ⟨i,h⟩ := cell_cover a u
  rw [fixedScore_eq h,cell_score h]

lemma sphere_integrable (σ : Measure (U E)) [IsFiniteMeasure σ] : Integrable (fun u : U E => (u:E)) σ :=
  Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1 (ae_of_all _ fun u => (unit_norm u).le)

lemma fixedScore_int (σ : Measure (U E)) [IsFiniteMeasure σ] (a b : Fin N → E) : Integrable (fixedScore a b) σ := by
  apply integrable_finset_sum
  intro i hi
  exact ((sphere_integrable σ).const_inner (b i)).indicator (cell_meas a i)

lemma fixedMean_eq (σ : Measure (U E)) [IsFiniteMeasure σ] (a b : Fin N → E) :
    fixedMean σ a b = ∫ u, fixedScore a b u ∂σ := by
  unfold fixedMean fixedScore
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator (cell_meas a i),moment]
    exact (integral_inner ((sphere_integrable σ).restrict) (b i)).symm
  · intro i hi
    exact ((sphere_integrable σ).const_inner (b i)).indicator (cell_meas a i)

lemma fixedMean_le (σ : Measure (U E)) [IsFiniteMeasure σ] (a b : Fin N → E) : fixedMean σ a b ≤ polyMean σ b := by
  rw [fixedMean_eq,polyMean]
  exact integral_mono (fixedScore_int σ a b) (score_int σ b) (fixedScore_le a b)

lemma fixedMean_self (σ : Measure (U E)) [IsFiniteMeasure σ] (a : Fin N → E) : fixedMean σ a a=polyMean σ a := by
  rw [fixedMean_eq,polyMean]
  exact integral_congr_ae (ae_of_all _ (fixedScore_self a))

/-- Equality in the fixed-cell averaging forces exact support equality at
all strict-winner directions, by full support of spherical measure. -/
lemma strict_equal (σ : Measure (U E)) [IsFiniteMeasure σ]
    (full : ∀ s : Set (U E), IsOpen s → s.Nonempty → σ s ≠ 0)
    {a b : Fin N → E} (h : fixedMean σ a b=polyMean σ b)
    {i : Fin N} {u : U E} (hu : strictWin a i u) : ⟪b i,(u:E)⟫_ℝ=score b u := by
  have ha : fixedScore a b =ᵐ[σ] (fun u => score b u) :=
    (integral_eq_iff_of_ae_le (fixedScore_int σ a b) (score_int σ b)
      (ae_of_all _ (fixedScore_le a b))).mp (by rw [← fixedMean_eq]; exact h)
  by_contra hn
  let S : Set (U E) := {u | strictWin a i u} ∩ {u | ⟪b i,(u:E)⟫_ℝ < score b u}
  have hS : IsOpen S := (strict_open a i).inter (isOpen_lt (continuous_const.inner continuous_subtype_val) ((score_cont b).comp continuous_subtype_val))
  have hU : u∈S := ⟨hu,lt_of_le_of_ne (score_ge b u i) hn⟩
  have h0 : σ S = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ha)
    intro v hv
    change ¬fixedScore a b v = score b v
    rw [fixedScore_eq (strict_cell hv.1)]
    exact ne_of_lt hv.2
  exact full S hS ⟨u,hU⟩ h0

end
end Hoehner
