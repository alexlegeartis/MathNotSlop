import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace BlockEval
noncomputable section
lemma uniform (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 (1/16))) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1/16 → |f t| ≤ M := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0:ℝ) (1/16)).Nonempty from ⟨0,le_rfl,by norm_num⟩) hf.abs
  exact ⟨|f x|, fun t ht hu => hx (show t ∈ Set.Icc (0:ℝ) (1/16) from ⟨ht.le,hu⟩)⟩

def a1 (t : ℝ) := t^2 * (2*(1-3*t)) / ((1-t)*(1-2*t))
lemma bound1 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1-4*t-10*t^2)| ≤ C*t^3 → |a1 t*x-c*t^2*(2-8*t-24*t^2)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (2*(1-3*t)) / ((1-t)*(1-2*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (48*t+4) / ((1-t)*(1-2*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have eq : a1 t*x-c*t^2*(2-8*t-24*t^2) =
      u t*(x-c*(1-4*t-10*t^2))*t^2 + v t*c*t^5 := by
    unfold a1 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero d1.ne' d2.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 2)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
def a2 (t : ℝ) := t^3 * (6*(1-4*t)) / ((1-t)*(1-2*t)*(1-3*t))
lemma bound2 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1-4*t)| ≤ C*t^2 → |a2 t*x-c*t^3*(6-12*t)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (6*(1-4*t)) / ((1-t)*(1-2*t)*(1-3*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (-72*t^2+168*t-42) / ((1-t)*(1-2*t)*(1-3*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have d3 : 0 < 1-3*t := by linarith
  have eq : a2 t*x-c*t^3*(6-12*t) =
      u t*(x-c*(1-4*t))*t^3 + v t*c*t^5 := by
    unfold a2 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero (mul_ne_zero d1.ne' d2.ne') d3.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 3)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
def a3 (t : ℝ) := t^4 * (46*(1-5*t)) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t))
lemma bound3 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1)| ≤ C*t^1 → |a3 t*x-c*t^4*(46)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (46*(1-5*t)) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (-1104*t^3+2300*t^2-1610*t+230) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have d3 : 0 < 1-3*t := by linarith
  have d4 : 0 < 1-4*t := by linarith
  have eq : a3 t*x-c*t^4*(46) =
      u t*(x-c*(1))*t^4 + v t*c*t^5 := by
    unfold a3 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero (mul_ne_zero (mul_ne_zero d1.ne' d2.ne') d3.ne') d4.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 4)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
def a4 (t : ℝ) := t^4 * (2*(1-6*t)*(1-7*t)) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t)*(1-5*t))
lemma bound4 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1)| ≤ C*t^1 → |a4 t*x-c*t^4*(2)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (2*(1-6*t)*(1-7*t)) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t)*(1-5*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (240*t^4-548*t^3+450*t^2-86*t+4) / ((1-t)*(1-2*t)*(1-3*t)*(1-4*t)*(1-5*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have d3 : 0 < 1-3*t := by linarith
  have d4 : 0 < 1-4*t := by linarith
  have d5 : 0 < 1-5*t := by linarith
  have eq : a4 t*x-c*t^4*(2) =
      u t*(x-c*(1))*t^4 + v t*c*t^5 := by
    unfold a4 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero d1.ne' d2.ne') d3.ne') d4.ne') d5.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 4)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
def a5 (t : ℝ) := t^3 * (8) / ((1-t)*(1-2*t))
lemma bound5 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1-4*t)| ≤ C*t^2 → |a5 t*x-c*t^3*(8-8*t)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (8) / ((1-t)*(1-2*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (16*t-40) / ((1-t)*(1-2*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have eq : a5 t*x-c*t^3*(8-8*t) =
      u t*(x-c*(1-4*t))*t^3 + v t*c*t^5 := by
    unfold a5 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero d1.ne' d2.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 3)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
def a6 (t : ℝ) := t^4 * (30) / ((1-t)*(1-2*t)*(1-3*t))
lemma bound6 (c C : ℝ) : ∃ M : ℝ, ∀ t x : ℝ, 0<t → t≤1/16 →
    |x-c*(1)| ≤ C*t^1 → |a6 t*x-c*t^4*(30)| ≤ M*t^5 := by
  let u : ℝ → ℝ := fun t => (30) / ((1-t)*(1-2*t)*(1-3*t))
  obtain ⟨uM,hu⟩ := uniform u (by
    unfold u
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  let v : ℝ → ℝ := fun t => (180*t^2-330*t+180) / ((1-t)*(1-2*t)*(1-3*t))
  obtain ⟨vM,hv⟩ := uniform v (by
    unfold v
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have h : t ≤ 1/16 := ht.2
      exact ne_of_gt (by repeat' first | apply mul_pos | linarith))
  refine ⟨uM*C + vM*|c|,?_⟩
  intro t x ht hupp he
  have d1 : 0 < 1-t := by linarith
  have d2 : 0 < 1-2*t := by linarith
  have d3 : 0 < 1-3*t := by linarith
  have eq : a6 t*x-c*t^4*(30) =
      u t*(x-c*(1))*t^4 + v t*c*t^5 := by
    unfold a6 u v
    simp only [div_mul_eq_mul_div]
    rw [div_sub' (mul_ne_zero (mul_ne_zero d1.ne' d2.ne') d3.ne'), ←add_div]
    congr 1
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos ht]
  rw [add_mul (uM*C)]
  apply add_le_add
  · have H := mul_le_mul (hu t ht hupp) he (abs_nonneg _) ((abs_nonneg _).trans (hu t ht hupp))
    exact (mul_le_mul_of_nonneg_right H (pow_nonneg ht.le 4)).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv t ht hupp) (abs_nonneg _)) (pow_nonneg ht.le 5)
theorem six (c C : ℝ) : ∃ K : ℝ, ∀ t S3 S4 S5 S6 W3 W4 : ℝ, 0<t → t≤1/16 →
    |S3-c*(1-4*t-10*t^2)| ≤ C*t^3 →
    |S4-c*(1-4*t)| ≤ C*t^2 →
    |S5-c*(1)| ≤ C*t^1 →
    |S6-c*(1)| ≤ C*t^1 →
    |W3-c*(1-4*t)| ≤ C*t^2 →
    |W4-c*(1)| ≤ C*t^1 →
    |a1 t*S3+a2 t*S4+a3 t*S5+a4 t*S6+a5 t*W3+a6 t*W4-c*(2*t^2+6*t^3+34*t^4)| ≤ K*t^5 := by
  obtain ⟨M1,h1⟩ := bound1 c C
  obtain ⟨M2,h2⟩ := bound2 c C
  obtain ⟨M3,h3⟩ := bound3 c C
  obtain ⟨M4,h4⟩ := bound4 c C
  obtain ⟨M5,h5⟩ := bound5 c C
  obtain ⟨M6,h6⟩ := bound6 c C
  refine ⟨M1+M2+M3+M4+M5+M6,?_⟩
  intro t S3 S4 S5 S6 W3 W4 ht hu e1 e2 e3 e4 e5 e6
  obtain ⟨l1,u1⟩ := abs_le.mp (h1 t S3 ht hu e1)
  obtain ⟨l2,u2⟩ := abs_le.mp (h2 t S4 ht hu e2)
  obtain ⟨l3,u3⟩ := abs_le.mp (h3 t S5 ht hu e3)
  obtain ⟨l4,u4⟩ := abs_le.mp (h4 t S6 ht hu e4)
  obtain ⟨l5,u5⟩ := abs_le.mp (h5 t W3 ht hu e5)
  obtain ⟨l6,u6⟩ := abs_le.mp (h6 t W4 ht hu e6)
  apply abs_le.mpr; constructor <;> linarith
end
end BlockEval
