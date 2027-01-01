import Quadratic
import Mathlib.Analysis.InnerProductSpace.Basic
open Finset Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace StochSep
variable {E : Type*} {Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

theorem variance_two (x y : E) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    a*‖x‖^2+b*‖y‖^2-‖a•x+b•y‖^2=a*b*‖x-y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [show b=1-a by linarith]
  ring

theorem variance_many {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) (hs : ∑ i,a i=1) :
    (∑ i,a i*‖t i‖^2)-‖∑ i,a i • t i‖^2 =
      ∑ i,a i*‖t i-(∑ j,a j • t j)‖^2 := by
  let m := ∑ i,a i • t i
  change _ - ‖m‖^2=∑ i,a i*‖t i-m‖^2
  have H (i : ι) : a i*‖t i-m‖^2=a i*‖t i‖^2-2*(a i*⟪t i,m⟫_ℝ)+a i*‖m‖^2 := by
    rw [norm_sub_sq_real]; ring
  have hinner : ∑ i,a i*⟪t i,m⟫_ℝ=‖m‖^2 := by
    simp_rw [←real_inner_smul_left]
    rw [←sum_inner]
    change ⟪m,m⟫_ℝ=_
    exact real_inner_self_eq_norm_sq _
  simp_rw [H,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,hinner,hs]
  ring

def StrongConvexProc (μ : Measure Ω) (D : Set E) (C : Ω→ℝ) (Z : E→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a b : ℝ, 0≤a → 0≤b → a+b=1 →
    ∀ᵐ w ∂μ,Z (a•x+b•y) w≤a*Z x w+b*Z y w-C w*a*b*‖x-y‖^2

theorem strongConvex_iff (μ : Measure Ω) (D : Set E) (C : Ω→ℝ) (Z : E→Ω→ℝ) :
    StrongConvexProc μ D C Z ↔ StrongQ μ D (fun x=>‖x‖^2) C Z := by
  constructor <;> intro H x hx y hy a b ha hb hs
  · filter_upwards [H x hx y hy a b ha hb hs] with w hw
    rw [variance_two x y ha hb hs]
    rwa [mul_assoc (C w) a b, mul_assoc (C w) (a*b) (‖x-y‖^2)] at hw
  · filter_upwards [H x hx y hy a b ha hb hs] with w hw
    rw [variance_two x y ha hb hs] at hw
    convert hw using 1 <;> ring

def StrongDistanceTuple (μ : Measure Ω) (D : Set E) (k : ℕ) (C : Ω→ℝ) (X Y : E→Ω→ℝ) : Prop :=
  ∀ n : ℕ, n≤k → ∀ t : Fin n→E, ∀ a : Fin n→ℝ,
    (∀ i,t i∈D) → (∀ i,0≤a i) → (∑ i,a i=1) →
    ∀ᵐ w ∂μ,X (∑ i,a i • t i) w≤∑ i,a i*Y (t i) w-
      C w*(∑ i,a i*‖t i-(∑ j,a j • t j)‖^2)

theorem distance_iff (μ : Measure Ω) (D : Set E) (k : ℕ) (C : Ω→ℝ) (X Y : E→Ω→ℝ) :
    StrongDistanceTuple μ D k C X Y ↔ StrongTuple μ D k (fun x=>‖x‖^2) C X Y := by
  constructor <;> intro H n hn t a ht ha hs
  · filter_upwards [H n hn t a ht ha hs] with w hw
    rwa [variance_many t a hs]
  · filter_upwards [H n hn t a ht ha hs] with w hw
    rwa [←variance_many t a hs]

theorem strong_separation [Module.Finite ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {D : Set E}
    {X Y : E→Ω→ℝ} (hD : Convex ℝ D) (hX : Process D X) (hY : Process D Y)
    {C : Ω→ℝ} (hC : Measurable C) :
    (∃ Z, Process D Z ∧ StrongConvexProc μ D C Z ∧ Sandwich μ D X Y Z) ↔
      StrongDistanceTuple μ D (Module.finrank ℝ E+1) C X Y := by
  simp_rw [strongConvex_iff,distance_iff]
  exact strongQ_separation hD hX hY (fun x=>‖x‖^2) hC

end StochSep
