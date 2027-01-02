import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace Langi
open Set Filter Topology
abbrev V := ℝ × ℝ
def dot (x y : V) : ℝ := x.1*y.1+x.2*y.2
def det (x y : V) : ℝ := x.1*y.2-x.2*y.1
def e₁ : V := (1,0)
def e₂ : V := (0,1)
def perp (x : V) : V := (-x.2,x.1)
lemma dot_comm (x y : V) : dot x y = dot y x := by unfold dot; ring
@[simp] lemma dot_zero (x : V) : dot x 0 = 0 := by simp [dot]
@[simp] lemma zero_dot (x : V) : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_add (x y z : V) : dot x (y+z) = dot x y + dot x z := by simp [dot]; ring
@[simp] lemma add_dot (x y z : V) : dot (x+y) z = dot x z + dot y z := by simp [dot]; ring
@[simp] lemma dot_smul (x y : V) (r : ℝ) : dot x (r • y) = r * dot x y := by simp [dot]; ring
@[simp] lemma smul_dot (x y : V) (r : ℝ) : dot (r • x) y = r * dot x y := by simp [dot]; ring
@[simp] lemma dot_neg (x y : V) : dot x (-y) = - dot x y := by simp [dot]; ring
@[simp] lemma neg_dot (x y : V) : dot (-x) y = - dot x y := by simp [dot]; ring
@[simp] lemma dot_sub (x y z : V) : dot x (y-z) = dot x y-dot x z := by simp [sub_eq_add_neg]
@[simp] lemma sub_dot (x y z : V) : dot (x-y) z = dot x z-dot y z := by simp [sub_eq_add_neg]
@[simp] lemma dot_e1 (x : V) : dot x e₁ = x.1 := by simp [dot,e₁]
@[simp] lemma dot_e2 (x : V) : dot x e₂ = x.2 := by simp [dot,e₂]
lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < dot x x := by
  by_contra! h
  have h1 : x.1 = 0 := by unfold dot at h; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  have h2 : x.2 = 0 := by unfold dot at h; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  exact hx (Prod.ext h1 h2)
lemma dot_ext {x y : V} (h : ∀ z, dot x z = dot y z) : x = y := by
  exact Prod.ext (by simpa using h e₁) (by simpa using h e₂)
@[simp] lemma det_self (x : V) : det x x = 0 := by unfold det; ring
@[simp] lemma det_add (x y z : V) : det x (y+z) = det x y+det x z := by simp [det]; ring
@[simp] lemma det_sub (x y z : V) : det x (y-z) = det x y-det x z := by simp [det]; ring
@[simp] lemma det_smul (x y : V) (r : ℝ) : det x (r • y) = r*det x y := by simp [det]; ring
lemma det_swap (x y : V) : det x y = -det y x := by unfold det; ring
@[simp] lemma dot_perp (x y : V) : dot (perp x) y = det x y := by simp [dot,perp,det]; ring
lemma perp_ne {x : V} (hx : x ≠ 0) : perp x ≠ 0 := by
  intro h; apply hx; apply Prod.ext
  · exact congrArg Prod.snd h
  · have H := congrArg Prod.fst h
    change -x.2 = 0 at H
    exact neg_eq_zero.mp H
lemma det_repr {x y : V} (hy : y ≠ 0) (h : det y x = 0) : ∃ r : ℝ, x = r • y := by
  by_cases h1 : y.1 = 0
  · have h2 : y.2 ≠ 0 := fun h2 => hy (Prod.ext h1 h2)
    refine ⟨x.2/y.2, Prod.ext ?_ ?_⟩
    · change x.1 = x.2/y.2*y.1
      unfold det at h
      rw [h1,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
      simp [h1,h.resolve_left h2]
    · change x.2 = x.2/y.2*y.2; field_simp
  · refine ⟨x.1/y.1, Prod.ext ?_ ?_⟩
    · change x.1 = x.1/y.1*y.1; field_simp
    · change x.2 = x.1/y.1*y.2
      unfold det at h
      field_simp
      linarith
lemma decompose {u v : V} (h : det u v ≠ 0) (x : V) :
    x = (det x v/det u v) • u + (det u x/det u v) • v := by
  apply Prod.ext
  · change x.1 = (det x v/det u v)*u.1+(det u x/det u v)*v.1
    field_simp
    unfold det; ring
  · change x.2 = (det x v/det u v)*u.2+(det u x/det u v)*v.2
    field_simp
    unfold det; ring
lemma perp_kernel {z x y : V} (hz : z ≠ 0) (hy : y ≠ 0)
    (hx : dot z x = 0) (hzy : dot z y = 0) : ∃ r : ℝ, x = r • y := by
  apply det_repr hy
  obtain H := dot_self_pos hz
  simp only [dot,det] at *
  have h1 : z.1 * (y.1*x.2-y.2*x.1)=0 := by linear_combination x.2*hzy-y.2*hx
  have h2 : z.2 * (y.1*x.2-y.2*x.1)=0 := by linear_combination y.1*hx-x.1*hzy
  rcases mul_eq_zero.mp h1 with h1|h1
  · rcases mul_eq_zero.mp h2 with h2|h2
    · simp [h1,h2] at H
    · exact h2
  · exact h1
structure Data where
  F : V → ℝ
  zero : F 0 = 0
  pos : ∀ x : V, x ≠ 0 → 0 < F x
  smul : ∀ (r : ℝ) (x : V), F (r • x) = |r| * F x
  add : ∀ x y, F (x+y) ≤ F x + F y
  strict : ∀ x y, F x = 1 → F y = 1 → x ≠ y → F ((1/2:ℝ) • (x+y)) < 1
  smooth : ∀ x : V, x ≠ 0 → ∃! z : V, dot z x = F x ∧ ∀ y, dot z y ≤ F y
namespace Data
variable (D : Data)
lemma nonneg (x : V) : 0 ≤ D.F x := by
  by_cases h : x=0
  · simp [h,D.zero]
  · exact (D.pos x h).le
lemma neg (x : V) : D.F (-x) = D.F x := by simpa using D.smul (-1) x
lemma zero_iff (x : V) : D.F x=0 ↔ x=0 := ⟨fun h => by by_contra hx; exact (D.pos x hx).ne' h, fun h => h ▸ D.zero⟩
lemma unit_ne {x : V} (h : D.F x=1) : x≠0 := by intro hx; simp [hx,D.zero] at h
noncomputable def g (x : V) : V := if h : x=0 then 0 else Classical.choose (D.smooth x h)
lemma support {x : V} (hx : x ≠ 0) : dot (D.g x) x = D.F x ∧ ∀ y, dot (D.g x) y ≤ D.F y := by
  rw [g,dif_neg hx]; exact (Classical.choose_spec (D.smooth x hx)).1
lemma self (x : V) : dot (D.g x) x = D.F x := by
  by_cases hx : x=0
  · simp [hx,D.zero]
  · exact (D.support hx).1
lemma le (x y : V) : dot (D.g x) y ≤ D.F y := by
  by_cases hx : x=0
  · simpa [g,hx] using D.nonneg y
  · exact (D.support hx).2 y
lemma g_ne {x : V} (hx : x≠0) : D.g x≠0 := by intro h; have H:= D.self x; rw [h,zero_dot] at H; exact (D.pos x hx).ne' H.symm
lemma g_unique {x z : V} (hx : x≠0) (h : dot z x = D.F x) (h' : ∀ y, dot z y ≤ D.F y) : z = D.g x := by
  rw [g,dif_neg hx]; exact (Classical.choose_spec (D.smooth x hx)).2 z ⟨h,h'⟩
lemma g_smul {r : ℝ} (hr : 0<r) (x : V) : D.g (r • x)=D.g x := by
  by_cases hx : x=0
  · simp [hx]
  · symm; apply D.g_unique (smul_ne_zero hr.ne' hx)
    · rw [dot_smul,D.self,D.smul,abs_of_pos hr]
    · exact D.le x
lemma g_neg (x : V) : D.g (-x) = -D.g x := by
  by_cases hx : x=0
  · simp [g,hx]
  · symm; apply D.g_unique (neg_ne_zero.mpr hx)
    · simp [D.self,D.neg]
    · intro y; simpa [D.neg] using D.le x (-y)
lemma support_abs (x y : V) : |dot (D.g x) y| ≤ D.F y := by
  rw [abs_le]; exact ⟨by have H:=D.le x (-y); rw [dot_neg,D.neg] at H; linarith, D.le x y⟩
lemma strict_support {x y : V} (hx : D.F x=1) (hy : D.F y=1) (hne : x≠y) : dot (D.g x) y < 1 := by
  have h := D.le x ((1/2:ℝ) • (x+y))
  rw [dot_smul,dot_add,D.self,hx] at h
  linarith [D.strict x y hx hy hne]
lemma normalized {x : V} (hx : x≠0) : D.F ((D.F x)⁻¹ • x)=1 := by rw [D.smul,abs_of_pos (inv_pos.mpr (D.pos x hx)),inv_mul_cancel₀ (D.pos x hx).ne']
lemma support_eq_ray {x y : V} (hx : x≠0) (hy : y≠0) (h : dot (D.g x) y=D.F y) : ∃ r : ℝ, 0<r ∧ y=r•x := by
  let a := (D.F x)⁻¹ • x
  let b := (D.F y)⁻¹ • y
  have ha : D.F a=1 := D.normalized hx
  have hb : D.F b=1 := D.normalized hy
  have hab : a=b := by
    by_contra H; have hh := D.strict_support ha hb H
    change dot (D.g ((D.F x)⁻¹ • x)) ((D.F y)⁻¹ • y) < 1 at hh
    rw [D.g_smul (inv_pos.mpr (D.pos x hx)),dot_smul,h,inv_mul_cancel₀ (D.pos y hy).ne'] at hh
    exact (lt_irrefl _ hh)
  refine ⟨D.F y / D.F x, div_pos (D.pos y hy) (D.pos x hx), ?_⟩
  have H := congrArg (fun w : V => D.F y • w) hab
  dsimp only [a,b] at H
  rw [smul_smul,smul_smul,mul_inv_cancel₀ (D.pos y hy).ne',one_smul,←div_eq_mul_inv] at H
  exact H.symm
lemma same_g_ray {x y : V} (hx : x≠0) (hy : y≠0) (h : D.g x=D.g y) : ∃ r : ℝ, 0<r ∧ y=r•x := by
  apply D.support_eq_ray hx hy; rw [h,D.self]
lemma dot_mono (x y : V) : dot (D.g x) (y-x) ≤ dot (D.g y) (y-x) := by
  simp only [dot_sub,D.self]; linarith [D.le x y,D.le y x]
end Data
end Langi
