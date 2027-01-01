import Base
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact
open scoped BigOperators Topology
open Filter Set
namespace Jackson
noncomputable section

theorem χ₀_smooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (χ₀ j) := first_smooth _
theorem χ_smooth (j : ℕ) (i : Fin (j+1)) : ContDiff ℝ (⊤ : ℕ∞) (χ j i) := bump_smooth _
theorem χ₀_bounds (j : ℕ) (x : ℝ) : 0≤χ₀ j x ∧ χ₀ j x≤1 := first_bounds _ _
theorem χ_bounds (j : ℕ) (i : Fin (j+1)) (x : ℝ) : 0≤χ j i x ∧ χ j i x≤1 := bump_bounds _ _

theorem χ₀_small (j : ℕ) {x : ℝ} (h : x^2≤1) : χ₀ j x=1 :=
  first_one (h.trans (B_pos j).le)
theorem χ_small (j : ℕ) (i : Fin (j+1)) {x : ℝ} (h : x^2≤1) : χ j i x=0 :=
  bump_zero_left (by linarith [B_pos j,A_ge j i])
theorem χ₀_far (j : ℕ) {x : ℝ} (h : D j≤x^2) : χ₀ j x=0 := by
  apply first_zero
  unfold D at h
  linarith [Nat.cast_nonneg (α:=ℝ) j]
theorem χ_far (j : ℕ) (i : Fin (j+1)) {x : ℝ} (h : D j≤x^2) : χ j i x=0 :=
  bump_zero_right (by linarith [A_le j i])

theorem compact_of_sq_support {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ x, a≤x^2 → f x=0) : HasCompactSupport f := by
  let R : ℝ := |a|+1
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -R) (b:= R))
  intro x hx
  have hn : x^2<a := by by_contra ht; exact hx (h x (le_of_not_gt ht))
  have ha : a≤|a| := le_abs_self a
  change -R≤x ∧ x≤R
  constructor
  · by_contra ht
    push Not at ht
    have hR : 0≤|a| := abs_nonneg _
    dsimp [R] at ht
    nlinarith [sq_nonneg (x+|a|+1), mul_nonneg (show 0≤-x from by linarith) (show 0≤-x-(|a|+1) from by linarith)]
  · by_contra ht
    push Not at ht
    have hR : 0≤|a| := abs_nonneg _
    dsimp [R] at ht
    nlinarith [mul_nonneg (show 0≤x from by linarith) (show 0≤x-(|a|+1) from by linarith)]

theorem χ₀_compact (j : ℕ) : HasCompactSupport (χ₀ j) :=
  compact_of_sq_support (fun _ h => χ₀_far j h)
theorem χ_compact (j : ℕ) (i : Fin (j+1)) : HasCompactSupport (χ j i) :=
  compact_of_sq_support (fun _ h => χ_far j i h)

theorem deriv_head_zero {a x : ℝ} (h : x^2<a ∨ a+1<x^2) : deriv (first a) x=0 := by
  have hc : ContinuousAt (fun y : ℝ => y^2) x := (continuous_id.pow 2).continuousAt
  rcases h with h | h
  · have H : first a =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
      exact first_one hy.le
    rw [H.deriv_eq,deriv_const]
  · have H : first a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
      exact first_zero hy.le
    rw [H.deriv_eq,deriv_const]
theorem deriv_bump_zero {a x : ℝ} (h : x^2<a ∨ (a+1<x^2 ∧ x^2<a+2) ∨ a+3<x^2) :
    deriv (bump a) x=0 := by
  have hc : ContinuousAt (fun y : ℝ => y^2) x := (continuous_id.pow 2).continuousAt
  rcases h with h | ⟨hl,hr⟩ | h
  · have H : bump a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hc.eventually_lt continuousAt_const h] with y hy
      exact bump_zero_left hy.le
    rw [H.deriv_eq,deriv_const]
  · have H : bump a =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuousAt_const.eventually_lt hc hl, hc.eventually_lt continuousAt_const hr] with y hy hz
      exact bump_one hy.le hz.le
    rw [H.deriv_eq,deriv_const]
  · have H : bump a =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt hc h] with y hy
      exact bump_zero_right hy.le
    rw [H.deriv_eq,deriv_const]

theorem deriv_head_mask (j : ℕ) (x : ℝ) (h : deriv (χ₀ j) x≠0) : mask j x=1 := by
  by_cases h₁ : x^2 < B j
  · exact False.elim (h (deriv_head_zero (Or.inl h₁)))
  by_cases h₂ : B j+1 < x^2
  · exact False.elim (h (deriv_head_zero (Or.inr h₂)))
  exact mask_head (le_of_not_gt h₁) (le_of_not_gt h₂)
theorem deriv_tail_mask (j : ℕ) (i : Fin (j+1)) (x : ℝ) (h : deriv (χ j i) x≠0) : mask j x=1 := by
  by_cases h₁ : x^2 < A j i
  · exact False.elim (h (deriv_bump_zero (Or.inl h₁)))
  by_cases h₂ : A j i+3 < x^2
  · exact False.elim (h (deriv_bump_zero (Or.inr (Or.inr h₂))))
  by_cases h₃ : x^2≤A j i+1
  · exact mask_tail_left i (le_of_not_gt h₁) h₃
  by_cases h₄ : A j i+2≤x^2
  · exact mask_tail_right i h₄ (le_of_not_gt h₂)
  exact False.elim (h (deriv_bump_zero (Or.inr (Or.inl ⟨lt_of_not_ge h₃,lt_of_not_ge h₄⟩))))

theorem bound_compact {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0<C ∧ ∀ x, |f x|≤C := by
  obtain ⟨C,hC⟩ := (hs.isCompact_range hc).bddAbove_image (continuous_abs.continuousOn : ContinuousOn (fun x : ℝ => |x|) _)
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x => ?_⟩
  apply (hC (show |f x| ∈ (fun x : ℝ => |x|) '' range f from ⟨f x,mem_range_self x,rfl⟩)).trans
  exact le_max_left _ _

theorem bounds_deriv (j : ℕ) : ∃ C : ℝ, 0<C ∧
    (∀ x, |deriv (χ₀ j) x|≤C) ∧ (∀ i x, |deriv (χ j i) x|≤C) := by
  classical
  obtain ⟨C,hC,h0⟩ := bound_compact
    ((χ₀_smooth j).continuous_deriv (by norm_num)) (χ₀_compact j).deriv
  have ht (i : Fin (j+1)) := bound_compact
    ((χ_smooth j i).continuous_deriv (by norm_num)) (χ_compact j i).deriv
  choose c hc hcs using ht
  let K := C+∑ i, c i
  have hsum : 0≤∑ i, c i := Finset.sum_nonneg fun i _ => (hc i).le
  refine ⟨K,by dsimp [K]; linarith,fun x => (h0 x).trans (by dsimp [K]; linarith),fun i x => ?_⟩
  have hle : c i≤∑ k,c k := Finset.single_le_sum (fun k _ => (hc k).le) (Finset.mem_univ i)
  exact (hcs i x).trans (by dsimp [K]; linarith)

def witness (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x : ℝ) : ℝ :=
  a*χ₀ j x+∑ i,c i*χ j i x

theorem witness_smooth (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (witness j a c) := by
  unfold witness
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ∑ i : Fin (j+1), c i*χ j i y) :=
    ContDiff.sum (s:=Finset.univ) (fun i _ => contDiff_const.mul (χ_smooth j i))
  exact (contDiff_const.mul (χ₀_smooth j)).add hs

theorem witness_small (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) {x : ℝ} (h : x^2≤1) :
    witness j a c x=a := by simp [witness,χ₀_small j h,fun i => χ_small j i h]

theorem witness_far (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) {x : ℝ} (h : D j≤x^2) :
    witness j a c x=0 := by simp [witness,χ₀_far j h,fun i => χ_far j i h]

theorem witness_compact (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) :
    HasCompactSupport (witness j a c) := compact_of_sq_support (fun _ h => witness_far j a c h)

theorem witness_even (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x : ℝ) :
    witness j a c (-x)=witness j a c x := by simp [witness,χ₀_even,χ_even]

theorem witness_deriv (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x : ℝ) :
    deriv (witness j a c) x = a*deriv (χ₀ j) x+∑ i,c i*deriv (χ j i) x := by
  have d0 := (χ₀_smooth j).differentiable (by norm_num)
  have di (i : Fin (j+1)) := (χ_smooth j i).differentiable (by norm_num)
  have hs : DifferentiableAt ℝ (fun y : ℝ => ∑ i,c i*χ j i y) x := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => ∑ i : Fin (j+1), c i*χ j i y) :=
      ContDiff.sum (s:=Finset.univ) (fun i _ => contDiff_const.mul (χ_smooth j i))
    exact (hh.differentiable (by norm_num)).differentiableAt
  unfold witness
  rw [deriv_fun_add ((d0.const_mul a).differentiableAt) hs,deriv_const_mul a d0.differentiableAt]
  congr 1
  rw [deriv_fun_sum (fun i _ => ((di i).const_mul _).differentiableAt)]
  apply Finset.sum_congr rfl
  intro i _
  exact deriv_const_mul _ (di i).differentiableAt

theorem witness_mask (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x : ℝ)
    (h : deriv (witness j a c) x≠0) : mask j x=1 := by
  by_contra hn
  have h0 : deriv (χ₀ j) x=0 := by by_contra hh; exact hn (deriv_head_mask j x hh)
  have hs (i : Fin (j+1)) : deriv (χ j i) x=0 := by by_contra hh; exact hn (deriv_tail_mask j i x hh)
  exact h (by simp [witness_deriv,h0,hs])

theorem witness_bound (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x : ℝ) :
    |witness j a c x|≤|a|+∑ i, |c i| := by
  unfold witness
  calc
    _ ≤ |a*χ₀ j x| + |∑ i,c i*χ j i x| := abs_add_le _ _
    _ ≤ |a|+∑ i, |c i| := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg (χ₀_bounds j x).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (χ₀_bounds j x).2
      · calc
          _ ≤ ∑ i, |c i*χ j i x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |c i| := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul,abs_of_nonneg (χ_bounds j i x).1]
            exact mul_le_of_le_one_right (abs_nonneg _) (χ_bounds j i x).2

theorem witness_deriv_bound (j : ℕ) (a : ℝ) (c : Fin (j+1) → ℝ) (x C : ℝ)
    (_hC : 0≤C) (h0 : |deriv (χ₀ j) x|≤C)
    (hi : ∀ i, |deriv (χ j i) x|≤C) :
    |deriv (witness j a c) x|≤C*(|a|+∑ i,|c i|) := by
  rw [witness_deriv]
  calc
    _ ≤ |a*deriv (χ₀ j) x|+|∑ i,c i*deriv (χ j i) x| := abs_add_le _ _
    _ ≤ |a| * C+∑ i, |c i| * C := by
      apply add_le_add
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
      · calc
          _ ≤ ∑ i, |c i*deriv (χ j i) x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i,|c i| * C := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hi i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring
end
end Jackson
