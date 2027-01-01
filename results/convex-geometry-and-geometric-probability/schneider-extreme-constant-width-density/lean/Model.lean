import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev U (E : Type*) [NormedAddCommGroup E] := {u : E // ‖u‖ = 1}
def opp (u : U E) : U E := ⟨-u.val, by simp [u.property]⟩
@[simp] theorem opp_val (u : U E) : (opp u).val = -u.val := rfl
@[simp] theorem opp_opp (u : U E) : opp (opp u) = u := by ext; simp
noncomputable def direction (x : E) (hx : x ≠ 0) : U E :=
  ⟨(‖x‖⁻¹ : ℝ) • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩
theorem direction_mul (x : E) (hx : x ≠ 0) : ‖x‖ • (direction x hx).val = x := by
  change ‖x‖ • ((‖x‖⁻¹ : ℝ) • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
def Selector (f : U E → E) : Prop :=
  (∀ u, f u - f (opp u) = u.val) ∧ ∀ u v, ‖f u - f v‖ ≤ 1
def Body (f : U E → E) : Set E := {z | ∀ u, ⟪u.val,z⟫_ℝ ≤ ⟪u.val,f u⟫_ℝ}
def Width (W : Set E) : Prop :=
  IsCompact W ∧ Convex ℝ W ∧ W.Nonempty ∧
  (∀ x∈W, ∀ y∈W, ‖x-y‖ ≤ 1) ∧ ∀ u : U E, ∃ x∈W, ∃ y∈W, x-y=u.val
def Mix (a : ℝ) (A B : Set E) : Set E :=
  {z | ∃ x∈A, ∃ y∈B, z = a • x + (1-a) • y}
def ExtremeWidth (W : Set E) : Prop :=
  Width W ∧ ∀ (a : ℝ), 0<a → a<1 → ∀ A B : Set E, Width A → Width B →
    W = Mix a A B → ∃ t v : E, A = (fun x => x+t) '' W ∧ B = (fun x => x+v) '' W
theorem inner_le_unit (u : U E) (v : E) (hv : ‖v‖ ≤ 1) : ⟪u.val,v⟫_ℝ ≤ 1 := by
  exact (real_inner_le_norm u.val v).trans (by simpa [u.property] using hv)
theorem inner_eq_unit (u : U E) (v : E) (hv : ‖v‖ ≤ 1) (h : ⟪u.val,v⟫_ℝ = 1) : v=u.val := by
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
  · simpa [u.property] using hv
  · simpa [real_inner_comm, u.property] using h
theorem norm_le_of_projections (v : E) (h : ∀ u : U E, ⟪u.val,v⟫_ℝ ≤ 1) : ‖v‖ ≤ 1 := by
  by_cases hv : v=0
  · simp [hv]
  · have H := h (direction v hv)
    change ⟪(‖v‖⁻¹ : ℝ) • v,v⟫_ℝ ≤ 1 at H
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at H
    have H' : (‖v‖⁻¹ : ℝ)*‖v‖^2=‖v‖ := by field_simp [norm_ne_zero_iff.mpr hv]
    rwa [H'] at H
theorem selector_mem {f : U E → E} (hf : Selector f) (v : U E) : f v ∈ Body f := by
  intro u
  have H := inner_le_unit u (f v-f (opp u)) (hf.2 v (opp u))
  have J := congrArg (fun w : E => ⟪u.val,w⟫_ℝ) (hf.1 u)
  simp only [inner_sub_right, real_inner_self_eq_norm_sq, u.property, one_pow] at H J
  linarith
theorem body_diam {f : U E → E} (hf : Selector f) {x y : E} (hx : x ∈ Body f) (hy : y ∈ Body f) :
    ‖x-y‖ ≤ 1 := by
  apply norm_le_of_projections
  intro u
  have H := hx u
  have J := hy (opp u)
  have K := congrArg (fun w : E => ⟪u.val,w⟫_ℝ) (hf.1 u)
  simp only [opp_val, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,u.property,one_pow] at J K ⊢
  linarith
theorem body_closed (f : U E → E) : IsClosed (Body f) := by
  unfold Body
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro u
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const
theorem body_convex (f : U E → E) : Convex ℝ (Body f) := by
  intro x hx y hy a b ha hb hab
  change ∀ u : U E, _
  intro u
  simp only [inner_add_right, real_inner_smul_right]
  have H := mul_le_mul_of_nonneg_left (hx u) ha
  have J := mul_le_mul_of_nonneg_left (hy u) hb
  calc
    a * ⟪u.val,x⟫_ℝ + b * ⟪u.val,y⟫_ℝ ≤ _ := add_le_add H J
    _ = _ := by rw [← add_mul, hab, one_mul]
theorem body_width [ProperSpace E] (e : U E) {f : U E → E} (hf : Selector f) : Width (Body f) := by
  have h := selector_mem hf e
  refine ⟨(isCompact_closedBall (f e) 1).of_isClosed_subset (body_closed f) ?_,
          body_convex f, ⟨f e,h⟩,fun x hx y hy => body_diam hf hx hy,?_⟩
  · intro x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using body_diam hf hx h
  · intro u
    exact ⟨f u, selector_mem hf u, f (opp u), selector_mem hf _, hf.1 u⟩
theorem diam_pair_unique {W : Set E} (hw : Width W) (u : U E) {x y z w : E}
    (hx : x∈W) (hy : y∈W) (hz : z∈W) (hw' : w∈W)
    (hxy : x-y=u.val) (hzw : z-w=u.val) : x=z ∧ y=w := by
  have h1 := inner_le_unit u (x-w) (hw.2.2.2.1 x hx w hw')
  have h2 := inner_le_unit u (z-y) (hw.2.2.2.1 z hz y hy)
  have hx' := congrArg (fun v : E => ⟪u.val,v⟫_ℝ) hxy
  have hz' := congrArg (fun v : E => ⟪u.val,v⟫_ℝ) hzw
  simp only [inner_sub_right,real_inner_self_eq_norm_sq,u.property,one_pow] at hx' hz' h1 h2
  have He : ⟪u.val,x-w⟫_ℝ = 1 := by rw [inner_sub_right]; linarith
  have hh := inner_eq_unit u (x-w) (hw.2.2.2.1 x hx w hw') He
  constructor
  · rw [← hzw] at hh
    exact sub_left_inj.mp hh
  · rw [← hxy] at hh
    exact (sub_right_inj.mp hh).symm
end CW
