import Base
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Strict
import Mathlib.Topology.Order.Compact
namespace Larman
noncomputable section
lemma F_closed : IsClosed K := isClosed_le F_cont continuous_const
lemma box_bounds {x : V} (hx : x ∈ K) :
    x ∈ Set.Icc ((-1,-1,-1,-1):V) ((1,1,1,1):V) := by
  have h := dot_bound hx
  unfold dot at h
  have h1 : x.1^2 ≤ 1 := by nlinarith [sq_nonneg x.2.1,sq_nonneg x.2.2.1,sq_nonneg x.2.2.2]
  have h2 : x.2.1^2 ≤ 1 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2.2.1,sq_nonneg x.2.2.2]
  have h3 : x.2.2.1^2 ≤ 1 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2.2]
  have h4 : x.2.2.2^2 ≤ 1 := by nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2.1]
  have bounds (t : ℝ) (ht : t^2 ≤ 1) : -1 ≤ t ∧ t ≤ 1 := by
    constructor <;> by_contra! h <;> nlinarith
  obtain ⟨h11,h12⟩ := bounds _ h1
  obtain ⟨h21,h22⟩ := bounds _ h2
  obtain ⟨h31,h32⟩ := bounds _ h3
  obtain ⟨h41,h42⟩ := bounds _ h4
  exact ⟨⟨h11,h21,h31,h41⟩,⟨h12,h22,h32,h42⟩⟩
theorem K_compact : IsCompact K := isCompact_Icc.of_isClosed_subset F_closed (fun _ hx => box_bounds hx)

lemma a_mix (x y : V) (r s : ℝ) (h : r+s=1) :
    a (r • x+s • y) = r*a x+s*a y-r*s*a (x-y) := by
  simp [a,smul_eq_mul]
  linear_combination ((r*x.1^2+s*y.1^2+r*x.2.1^2+s*y.2.1^2)) * h
lemma b_mix (x y : V) (r s : ℝ) (h : r+s=1) :
    b (r • x+s • y) = r*b x+s*b y-r*s*b (x-y) := by
  simp [b,smul_eq_mul]
  linear_combination ((r*x.2.2.1^2+s*y.2.2.1^2+r*x.2.2.2^2+s*y.2.2.2^2)) * h
lemma sq_mix (A B r s : ℝ) (h : r+s=1) :
    (r*A+s*B)^2 = r*A^2+s*B^2-r*s*(A-B)^2 := by
  linear_combination (r*A^2+s*B^2)*h
theorem K_strictConvex : StrictConvex ℝ K := by
  intro x hx y hy hxy r s hr hs hrs
  apply strict_mem
  change F x ≤ 1 at hx
  change F y ≤ 1 at hy
  have hA := a_mix x y r s hrs
  have hB := b_mix x y r s hrs
  have hr0 : 0 ≤ r*s := mul_nonneg hr.le hs.le
  have hA' : a (r • x+s • y) ≤ r*a x+s*a y := by nlinarith [mul_nonneg hr0 (a_nonneg (x-y))]
  have hAsq : (a (r • x+s • y))^2 ≤ (r*a x+s*a y)^2 := by
    exact pow_le_pow_left₀ (a_nonneg _) hA' 2
  have hsq := sq_mix (a x) (a y) r s hrs
  have hsq' : (r*a x+s*a y)^2 ≤ r*(a x)^2+s*(a y)^2 := by
    nlinarith [mul_nonneg hr0 (sq_nonneg (a x-a y))]
  have hne : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos := mul_pos (mul_pos hr hs) (dot_pos hne)
  rw [dot_self] at hpos
  have H := hAsq.trans hsq'
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hx hr.le) (mul_le_mul_of_nonneg_left hy hs.le)
  unfold F at *
  nlinarith
theorem K_central (x : V) : x ∈ K ↔ -x ∈ K := by change F x ≤ 1 ↔ F (-x) ≤ 1; rw [F_neg]
end
end Larman
