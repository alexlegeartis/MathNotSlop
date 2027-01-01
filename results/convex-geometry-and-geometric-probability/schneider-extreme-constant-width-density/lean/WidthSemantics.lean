import Representation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Traditional width-one support slab condition with attained supporting points. -/
def SlabWidth (W : Set E) : Prop :=
  IsCompact W ∧ Convex ℝ W ∧ W.Nonempty ∧
  ∀ u : U E, ∃ l r : E, l∈W ∧ r∈W ∧ ⟪u.val,r-l⟫_ℝ=1 ∧
    ∀ z∈W, ⟪u.val,l⟫_ℝ≤⟪u.val,z⟫_ℝ ∧ ⟪u.val,z⟫_ℝ≤⟪u.val,r⟫_ℝ
theorem width_iff_slab (W : Set E) : Width W ↔ SlabWidth W := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro u
    obtain ⟨r,hr,l,hl,he⟩ := h.2.2.2.2 u
    refine ⟨l,r,hl,hr,by rw [he,real_inner_self_eq_norm_sq,u.property]; norm_num,?_⟩
    intro z hz
    have H := inner_le_unit u (r-z) (h.2.2.2.1 r hr z hz)
    have J := inner_le_unit u (z-l) (h.2.2.2.1 z hz l hl)
    have K := congrArg (fun x : E => ⟪u.val,x⟫_ℝ) he
    simp only [inner_sub_right, real_inner_self_eq_norm_sq,u.property,one_pow] at H J K
    constructor <;> linarith
  · intro h
    have diam (x : E) (hx : x∈W) (y : E) (hy : y∈W) : ‖x-y‖≤1 := by
      apply norm_le_of_projections
      intro u
      obtain ⟨l,r,hl,hr,he,H⟩ := h.2.2.2 u
      rw [inner_sub_right] at he ⊢
      linarith [(H x hx).2,(H y hy).1]
    refine ⟨h.1,h.2.1,h.2.2.1,diam,?_⟩
    intro u
    obtain ⟨l,r,hl,hr,he,H⟩ := h.2.2.2 u
    exact ⟨r,hr,l,hl,inner_eq_unit u (r-l) (diam r hr l hl) he⟩
/-- Uniform support error transfers to actual Hausdorff distance by nearest-point separation.
We use the exact two-sided closed-neighborhood condition first. -/
def Close (ε : ℝ) (W V : Set E) : Prop :=
  (∀ x∈W, ∃ y∈V, ‖x-y‖≤ε) ∧ (∀ y∈V, ∃ x∈W, ‖x-y‖≤ε)
theorem close_support {f g : U E→E} (hf : Selector f) (hg : Selector g)
    {ε : ℝ} (h : Close ε (Body f) (Body g)) :
    ∀ u, |⟪u.val,f u⟫_ℝ-⟪u.val,g u⟫_ℝ|≤ε := by
  intro u
  obtain ⟨y,hy,H⟩ := h.1 _ (selector_mem hf u)
  obtain ⟨x,hx,J⟩ := h.2 _ (selector_mem hg u)
  have H' := real_inner_le_norm u.val (f u-y)
  have J' := real_inner_le_norm u.val (g u-x)
  rw [norm_sub_rev] at J'
  simp only [inner_sub_right,u.property,one_mul] at H' J'
  have Hs := hy u
  have Js := hx u
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem closest_projection {W : Set E} (hc : Convex ℝ W) {x y : E} (hy : y∈W)
    (hmin : ∀ z∈W, ‖x-y‖≤‖x-z‖) {z : E} (hz : z∈W) : ⟪x-y,z-y⟫_ℝ≤0 := by
  by_contra! h
  let c : ℝ := ⟪x-y,z-y⟫_ℝ
  have hc' : 0<c := h
  have hzy : z-y≠0 := by intro H; simp [c,H] at hc'
  let t : ℝ := min 1 (c/(‖z-y‖^2))
  have ht : 0<t := lt_min (by norm_num) (div_pos hc' (by positivity))
  have ht1 : t≤1 := min_le_left _ _
  have ht2 : t≤c/(‖z-y‖^2) := min_le_right _ _
  have hw : y+t•(z-y)∈W := by
    have H := hc hy hz (sub_nonneg.mpr ht1) ht.le (show 1-t+t=1 by ring)
    convert H using 1 <;> module
  have H := hmin _ hw
  have H2 : ‖x-y‖^2≤‖x-(y+t•(z-y))‖^2 := by gcongr
  rw [show x-(y+t•(z-y))=(x-y)-t•(z-y) by abel,
      norm_sub_sq_real (x-y) (t•(z-y)),real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at H2
  have H3 : t*‖z-y‖^2≤c := (le_div_iff₀ (by positivity : 0<‖z-y‖^2)).mp ht2
  have H4 := mul_le_mul_of_nonneg_left H3 ht.le
  nlinarith [mul_pos ht hc']
theorem support_close [ProperSpace E] (e : U E) {f g : U E→E} (hf : Selector f) (hg : Selector g)
    {ε : ℝ} (he : 0≤ε) (h : ∀ u, |⟪u.val,f u⟫_ℝ-⟪u.val,g u⟫_ℝ|≤ε) :
    Close ε (Body f) (Body g) := by
  have one {f g : U E→E} (hf : Selector f) (hg : Selector g)
      (h : ∀ u, ⟪u.val,f u⟫_ℝ-⟪u.val,g u⟫_ℝ≤ε) (x : E) (hx : x∈Body f) :
      ∃ y∈Body g, ‖x-y‖≤ε := by
    obtain ⟨y,hy,hmin⟩ := (body_width e hg).1.exists_isMinOn ⟨g e,selector_mem hg e⟩
      (continuous_const.sub continuous_id).norm.continuousOn
    refine ⟨y,hy,?_⟩
    by_contra! hn
    have hxy : x-y≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_le_of_lt he hn))
    let u := direction (x-y) hxy
    have HP := closest_projection (body_convex g) hy (fun z hz => hmin hz) (selector_mem hg u)
    have HP' : ⟪u.val,g u-y⟫_ℝ≤0 := by
      change ⟪(‖x-y‖⁻¹:ℝ)•(x-y),g u-y⟫_ℝ≤0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) HP
    have Hx := hx u
    have Hu := h u
    have Hn : ⟪u.val,x-y⟫_ℝ=‖x-y‖ := by
      change ⟪(‖x-y‖⁻¹:ℝ)•(x-y),x-y⟫_ℝ=‖x-y‖
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hxy]
    rw [inner_sub_right] at HP' Hn
    linarith
  refine ⟨one hf hg (fun u => (abs_le.mp (h u)).2),?_⟩
  intro y hy
  obtain ⟨x,hx,H⟩ := one hg hf (fun u => by linarith [(abs_le.mp (h u)).1]) y hy
  exact ⟨x,hx,by simpa [norm_sub_rev] using H⟩
end CW
