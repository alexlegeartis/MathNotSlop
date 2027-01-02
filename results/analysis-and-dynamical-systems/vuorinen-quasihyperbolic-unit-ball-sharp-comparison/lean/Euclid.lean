import Ball
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace QHyp
open Set Filter
open scoped Topology
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+2))
noncomputable def v2 (n : ℕ) (a b : ℝ) : V n :=
  EuclideanSpace.single 0 a + EuclideanSpace.single 1 b
theorem zero_ne_one (n : ℕ) : (0 : Fin (n+2)) ≠ 1 := by
  intro H
  have E := congrArg Fin.val H
  simp at E
theorem v2_apply (n : ℕ) (a b : ℝ) (i : Fin (n+2)) :
  v2 n a b i = (if i=0 then a else 0)+(if i=1 then b else 0) := by
  simp [v2,PiLp.single_apply]
@[simp] theorem v2_zero (n : ℕ) : v2 n 0 0 = 0 := by ext i; simp [v2_apply]
@[simp] theorem v2_first (n : ℕ) (a b : ℝ) : v2 n a b 0 = a := by
  simp [v2_apply,zero_ne_one]
theorem v2_sub (n : ℕ) (a b c d : ℝ) : v2 n a b-v2 n c d=v2 n (a-c) (b-d) := by
  ext i
  simp only [PiLp.sub_apply,v2_apply]
  split_ifs <;> ring
theorem v2_norm_sq (n : ℕ) (a b : ℝ) : ‖v2 n a b‖^2=a^2+b^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ i : Fin (n+2), (v2 n a b i)^2 =
       (if i=0 then a^2 else 0)+(if i=1 then b^2 else 0) := by
    intro i
    rw [v2_apply]
    split_ifs with h0 h1 <;> simp_all [zero_ne_one]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
theorem v2_norm (n : ℕ) (a b : ℝ) : ‖v2 n a b‖=√(a^2+b^2) := by
  rw [←v2_norm_sq,Real.sqrt_sq (norm_nonneg _)]
theorem v2_cont {Z : Type*} [TopologicalSpace Z] {a b : Z→ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => v2 n (a x) (b x)) := by
  have H (c : ℝ) (i : Fin (n+2)) : EuclideanSpace.single i c = c • (EuclideanSpace.single i (1:ℝ)) := by
    ext j
    simp [PiLp.single_apply]
  have h : (fun x => v2 n (a x) (b x)) = (fun x => a x • EuclideanSpace.single (0 : Fin (n+2)) (1:ℝ) + b x • EuclideanSpace.single (1 : Fin (n+2)) (1:ℝ)) := by
    funext x; unfold v2; rw [H (a x) 0,H (b x) 1]
  rw [h]; exact (ha.smul continuous_const).add (hb.smul continuous_const)
theorem coord_le_norm (x : V n) (i : Fin (n+2)) : x i ≤ ‖x‖ := by
  have H : (x i)^2 ≤ ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f:=fun i => (x i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg x]
def deltaH (x : V n) : ℝ := 1-x 0
theorem deltaH_cont : Continuous (@deltaH n) := continuous_const.sub (PiLp.continuous_apply 2 (fun _ : Fin (n+2) => ℝ) 0)
theorem ball_half (x : V n) : deltaB x≤deltaH x := by
  unfold deltaB deltaH
  linarith [coord_le_norm x 0]
/-- Klén--Vuorinen--Zhang, Lemma 2.9 (2.10), using the explicit ball
 hyperbolic distance (2.2); k denotes the genuine rectifiable path metric. -/
def BallUpper (n : ℕ) : Prop :=
  ∀ x y : V n, 0<deltaB x → 0<deltaB y →
    k deltaB x y ≤ ((1+max ‖x‖ ‖y‖)/2)*(2*Real.arsinh (‖x-y‖/√((1-‖x‖^2)*(1-‖y‖^2))))
/-- Hyperbolic distance in a half space (Vuorinen, §4.1 (4.3)).
    Reflection and translation turn z₀<1 into the upper half space. -/
def HalfFormula (n : ℕ) : Prop :=
  ∀ x y : V n, 0<deltaH x → 0<deltaH y →
    k deltaH x y = 2*Real.arsinh (‖x-y‖/(2*√(deltaH x*deltaH y)))
theorem half_lower {x y : V n} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    k deltaH x y≤k deltaB x y :=
  k_domain_mono (ball_path hx hy) deltaB_cont deltaH_cont (fun z _ => ball_half z)
end QHyp
