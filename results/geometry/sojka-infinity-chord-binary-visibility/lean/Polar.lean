import Visibility
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric
open scoped RealInnerProductSpace
namespace SOJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reflection through p, with the pointwise preimage definition. -/
def reflect (p : E) (K : Set E) : Set E := {x | p+p-x ∈ K}

def shift (p : E) (K : Set E) : Set E := {x | x+p ∈ K}

theorem reflect_invol (p : E) (K : Set E) : reflect p (reflect p K) = K := by
  ext x
  change p+p-(p+p-x) ∈ K ↔ x ∈ K
  rw [sub_sub_cancel]

theorem reflect_closed (p : E) {K : Set E} (h : IsClosed K) : IsClosed (reflect p K) :=
  h.preimage (continuous_const.sub continuous_id)

theorem reflect_convex (p : E) {K : Set E} (h : Convex ℝ K) : Convex ℝ (reflect p K) := by
  intro x hx y hy a b ha hb hab
  change p+p-x ∈ K at hx
  change p+p-y ∈ K at hy
  change p+p-(a • x+b • y) ∈ K
  have he : p+p-(a • x+b • y) = a • (p+p-x)+b • (p+p-y) := by
    calc
      _ = (a+b) • (p+p) - (a • x+b • y) := by rw [hab,one_smul]
      _ = _ := by module
  rw [he]
  exact h hx hy ha hb hab

theorem shift_closed (p : E) {K : Set E} (h : IsClosed K) : IsClosed (shift p K) :=
  h.preimage (continuous_id.add continuous_const)

theorem shift_convex (p : E) {K : Set E} (h : Convex ℝ K) : Convex ℝ (shift p K) := by
  intro x hx y hy a b ha hb hab
  change x+p ∈ K at hx
  change y+p ∈ K at hy
  change a • x+b • y+p ∈ K
  have he : a • x+b • y+p = a • (x+p)+b • (y+p) := by
    calc
      _ = a • x+b • y+(a+b) • p := by rw [hab,one_smul]
      _ = _ := by module
  rw [he]
  exact h hx hy ha hb hab

/-- One-sided polar. The symmetry, if present, follows from the set. -/
def polar (K : Set E) : Set E := {v | ∀ x ∈ K, ⟪v,x⟫ ≤ 1}

theorem polar_zero (K : Set E) : (0:E) ∈ polar K := by simp [polar]

theorem polar_antitone {A B : Set E} (h : A ⊆ B) : polar B ⊆ polar A :=
  fun _ hv x hx => hv x (h hx)

theorem polar_closed (K : Set E) : IsClosed (polar K) := by
  have he : polar K = ⋂ x : K, {v | ⟪v,x.val⟫ ≤ 1} := by ext v; simp [polar]
  rw [he]
  exact isClosed_iInter (fun x => isClosed_le (continuous_id.inner continuous_const) continuous_const)

theorem polar_convex (K : Set E) : Convex ℝ (polar K) := by
  intro u hu v hv a b ha hb hab
  intro x hx
  have hu' := hu x hx
  have hv' := hv x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  calc
    a*⟪u,x⟫+b*⟪v,x⟫ ≤ a*1+b*1 :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    _ = 1 := by linarith

theorem polar_bipolar {K : Set E} (hc : Convex ℝ K) (hcl : IsClosed K)
    (h0 : (0:E) ∈ K) : polar (polar K) = K := by
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    obtain ⟨f,c,hf,hx'⟩ := geometric_hahn_banach_closed_point hc hcl hn
    have hcpos : 0 < c := by simpa using hf 0 h0
    let v : E := (c⁻¹ : ℝ) • (InnerProductSpace.toDual ℝ E).symm f
    have he (y : E) : ⟪v,y⟫ = f y / c := by
      dsimp [v]
      rw [real_inner_smul_left,InnerProductSpace.toDual_symm_apply, div_eq_mul_inv, mul_comm]
    have hv : v ∈ polar K := by
      intro y hy
      rw [he, div_le_one hcpos]
      exact (hf y hy).le
    have hxv := hx v hv
    rw [real_inner_comm,he,div_le_one hcpos] at hxv
    linarith
  · intro x hx v hv
    rw [real_inner_comm]
    exact hv x hx

theorem polar_union (A B : Set E) : polar (A ∪ B) = polar A ∩ polar B := by
  ext v
  constructor
  · intro h
    exact ⟨fun x hx=>h x (Or.inl hx), fun x hx=>h x (Or.inr hx)⟩
  · intro h x hx
    exact hx.elim (h.1 x) (h.2 x)

theorem polar_neg (K : Set E) : polar (reflect 0 K) = reflect 0 (polar K) := by
  ext v
  change (∀ x ∈ reflect 0 K, ⟪v,x⟫ ≤ 1) ↔ (0+0-v) ∈ polar K
  simp only [zero_add,zero_sub]
  constructor
  · intro h x hx
    have hnx : -x ∈ reflect (0:E) K := by simpa [reflect] using hx
    simpa [inner_neg_right,inner_neg_left] using h (-x) hnx
  · intro h x hx
    have hnx : -x ∈ K := by simpa [reflect] using hx
    simpa [inner_neg_left,inner_neg_right] using h (-x) hnx

theorem polar_clhull (K : Set E) : polar (closure (convexHull ℝ K)) = polar K := by
  apply Subset.antisymm (polar_antitone (subset_convexHull ℝ K |>.trans subset_closure))
  intro v hv
  let L : Set E := {x | ⟪v,x⟫ ≤ 1}
  have hL : Convex ℝ L := by
    intro x hx y hy a b ha hb hab
    change ⟪v,x⟫ ≤ 1 at hx
    change ⟪v,y⟫ ≤ 1 at hy
    change ⟪v,a • x+b • y⟫ ≤ 1
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    calc
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hLc : IsClosed L := isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hKL : K ⊆ L := hv
  exact closure_minimal (convexHull_min hKL hL) hLc

/-- Polar of a symmetric intersection, proved through bipolarity. -/
theorem polar_inter_reflect {M : Set E} (hc : Convex ℝ M) (hcl : IsClosed M)
    (h0 : (0:E) ∈ M) :
    polar (M ∩ reflect 0 M) = closure (convexHull ℝ (polar M ∪ reflect 0 (polar M))) := by
  let T := polar M ∪ reflect 0 (polar M)
  let V := closure (convexHull ℝ T)
  have hV0 : (0:E) ∈ V := subset_closure (subset_convexHull ℝ T (Or.inl (polar_zero M)))
  have hpV : polar V = M ∩ reflect 0 M := by
    dsimp [V,T]
    rw [polar_clhull,polar_union,polar_neg,polar_bipolar hc hcl h0]
  have hV := polar_bipolar (convex_convexHull ℝ T).closure isClosed_closure hV0
  rw [hpV] at hV
  exact hV

theorem polar_compact {K : Set E} (r : ℝ) (hr : 0 < r)
    (hball : closedBall (0:E) r ⊆ K) : IsCompact (polar K) := by
  refine isCompact_closedBall (0:E) (1/r) |>.of_isClosed_subset (polar_closed K) ?_
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  by_cases hv0 : v=0
  · simp [hv0,hr.le]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let x := (r/‖v‖) • v
    have hxnorm : ‖x‖ = r := by
      dsimp [x]
      rw [norm_smul,Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hn.le), div_mul_cancel₀ _ hn.ne']
    have hxK := hball (show x ∈ closedBall (0:E) r by rw [mem_closedBall,dist_zero_right,hxnorm])
    have hvx := hv x hxK
    change ⟪v,x⟫ ≤ 1 at hvx
    rw [show ⟪v,x⟫ = r*‖v‖ by
      dsimp [x]
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp] at hvx
    exact (le_div_iff₀ hr).2 (by simpa [mul_comm] using hvx)

theorem polar_compact_of_interior {K : Set E} (h0 : (0:E) ∈ interior K) : IsCompact (polar K) := by
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0) with ⟨r,hr,hb⟩
  exact polar_compact (r/2) (by linarith) ((closedBall_subset_ball (by linarith)).trans hb)

end SOJ
