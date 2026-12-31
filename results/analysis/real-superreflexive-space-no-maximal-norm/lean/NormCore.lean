import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Tactic

noncomputable section
namespace MaximalNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equivalent real norm, using the reference norm for its comparison bounds. -/
structure EqNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  nonneg : ∀ x, 0 ≤ val x
  zero : val 0 = 0
  add_le : ∀ x y, val (x+y) ≤ val x + val y
  smul : ∀ (c : ℝ) x, val (c • x) = |c| * val x
  lower : ∃ c > 0, ∀ x, c * ‖x‖ ≤ val x
  upper : ∃ C > 0, ∀ x, val x ≤ C * ‖x‖

def Isometries (p : EqNorm E) : Set (E →L[ℝ] E) :=
  {g | Function.Bijective g ∧ ∀ x, p.val (g x) = p.val x}

def IsMaximal (p : EqNorm E) : Prop :=
  ∀ r : EqNorm E, Isometries p ⊆ Isometries r → Isometries p = Isometries r

def Sphere (p : EqNorm E) : Set E := {x | p.val x = 1}

def IsAlmostTransitive (p : EqNorm E) : Prop :=
  ∀ x ∈ Sphere p, ∀ y ∈ Sphere p, ∀ ε > 0,
    ∃ g ∈ Isometries p, ‖g x - y‖ < ε

def referenceNorm : EqNorm E where
  val := norm
  nonneg := norm_nonneg
  zero := norm_zero
  add_le := norm_add_le
  smul := by intro c x; rw [norm_smul, Real.norm_eq_abs]
  lower := ⟨1, by norm_num, by simp⟩
  upper := ⟨1, by norm_num, by simp⟩

lemma eqNorm_pos (p : EqNorm E) {x : E} (hx : x ≠ 0) : 0 < p.val x := by
  obtain ⟨c,hc,h⟩ := p.lower
  exact lt_of_lt_of_le (mul_pos hc (norm_pos_iff.mpr hx)) (h x)

lemma eqNorm_continuous (p : EqNorm E) : Continuous p.val := by
  obtain ⟨C,hC,h⟩ := p.upper
  have hd (x y : E) : p.val x - p.val y ≤ C * ‖x-y‖ := by
    have hh := p.add_le (x-y) y
    rw [sub_add_cancel] at hh
    linarith [h (x-y)]
  have he (x y : E) : |p.val x - p.val y| ≤ C * ‖x-y‖ := by
    rw [abs_le]
    constructor
    · have h' := hd y x
      rw [norm_sub_rev] at h'
      linarith
    · exact hd x y
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε/C, div_pos hε hC, ?_⟩
  intro y hy
  rw [Real.dist_eq]
  have hxy := he y x
  rw [dist_eq_norm] at hy
  exact lt_of_le_of_lt hxy (by nlinarith [(lt_div_iff₀ hC).mp hy])

def reflection (P : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (2 : ℝ) • P

lemma refl_apply (P : E →L[ℝ] E) (x : E) :
    reflection P x = x - (2 : ℝ) • P x := rfl

lemma refl_involutive (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) :
    Function.Involutive (reflection P) := by
  intro x
  simp only [refl_apply, map_sub, map_smul, hP]
  module

lemma refl_commute (P g : E →L[ℝ] E) (h : ∀ x, P (g x) = g (P x)) :
    ∀ x, reflection P (g x) = g (reflection P x) := by
  intro x
  simp only [refl_apply, map_sub, map_smul, h]

def symmetrized (p : EqNorm E) (r : E →L[ℝ] E) : EqNorm E where
  val x := max (p.val x) (p.val (r x))
  nonneg x := le_trans (p.nonneg x) (le_max_left _ _)
  zero := by simp [p.zero]
  add_le x y := by
    simp only [map_add]
    apply max_le
    · exact le_trans (p.add_le x y) (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (p.add_le (r x) (r y)) (add_le_add (le_max_right _ _) (le_max_right _ _))
  smul c x := by
    simp only [map_smul, p.smul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg c)]
  lower := by
    obtain ⟨c,hc,h⟩ := p.lower
    exact ⟨c,hc,fun x => (h x).trans (le_max_left _ _)⟩
  upper := by
    obtain ⟨C,hC,h⟩ := p.upper
    refine ⟨C * max 1 ‖r‖, mul_pos hC (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
    intro x
    apply max_le
    · calc
        p.val x ≤ C * ‖x‖ := h x
        _ ≤ C * max 1 ‖r‖ * ‖x‖ := by
          calc C * ‖x‖ = C * 1 * ‖x‖ := by ring
               _ ≤ C * max 1 ‖r‖ * ‖x‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left 1 ‖r‖) hC.le) (norm_nonneg x)
    · calc
        p.val (r x) ≤ C * ‖r x‖ := h _
        _ ≤ C * (‖r‖ * ‖x‖) := mul_le_mul_of_nonneg_left (r.le_opNorm x) hC.le
        _ ≤ C * max 1 ‖r‖ * ‖x‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 ‖r‖) hC.le) (norm_nonneg x)

lemma symmetrized_contains (p : EqNorm E) (r : E →L[ℝ] E)
    (hc : ∀ g ∈ Isometries p, ∀ x, r (g x) = g (r x)) :
    Isometries p ⊆ Isometries (symmetrized p r) := by
  intro g hg
  refine ⟨hg.1, ?_⟩
  intro x
  change max (p.val (g x)) (p.val (r (g x))) = max (p.val x) (p.val (r x))
  rw [hc g hg x, hg.2 x, hg.2 (r x)]

lemma involution_mem_symmetrized (p : EqNorm E) (r : E →L[ℝ] E)
    (hr : Function.Involutive r) : r ∈ Isometries (symmetrized p r) := by
  refine ⟨⟨hr.injective,hr.surjective⟩, ?_⟩
  intro x
  change max (p.val (r x)) (p.val (r (r x))) = max (p.val x) (p.val (r x))
  rw [hr x, max_comm]

end MaximalNorm

