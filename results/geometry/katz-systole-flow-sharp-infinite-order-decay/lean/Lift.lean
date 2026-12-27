module

public import Twisted

@[expose] public section

/-! C¹ lifts of nonzero winding on the round sphere times the line.
The fixed real block has dimension d, ordinarily one or two. -/

noncomputable section
open Set Real intervalIntegral
namespace Katz

structure Model (m d : ℕ) where
  θ : Fin m → ℝ
  lo : ∀ j, 0 ≤ θ j
  hi : ∀ j, θ j ≤ π
  top : Fin m
  largest : ∀ j, θ j ≤ θ top
  axis : Fin d
  R : ℝ
  pos : 0 < R
  small : R * θ top ≤ 1

variable {m d : ℕ}

structure Lift (G : Model m d) where
  k : ℤ
  nz : k ≠ 0
  z : Fin m → ℝ → ℂ
  w : Fin d → ℝ → ℝ
  τ : ℝ → ℝ
  dz : Fin m → ℝ → ℂ
  dw : Fin d → ℝ → ℝ
  v : ℝ → ℝ
  zder : ∀ j s, HasDerivAt (z j) (dz j s) s
  wder : ∀ j s, HasDerivAt (w j) (dw j s) s
  τder : ∀ s, HasDerivAt τ (v s) s
  dzc : ∀ j, Continuous (dz j)
  dwc : ∀ j, Continuous (dw j)
  vc : Continuous v
  sphere : ∀ s ∈ Icc (0 : ℝ) 1,
    (∑ j, ‖z j s‖^2) + (∑ i, (w i s)^2) = G.R^2
  twist : ∀ j, z j 1 = phase (k * G.θ j) 1 * z j 0
  fixed : ∀ j, w j 1 = w j 0
  winding : τ 1 = τ 0 + k

variable (G : Model m d)

/-- Largest value of the quadratic weight on the sphere. -/
def Model.U := G.R^2 * (G.θ G.top)^2

def pole : Lift G where
  k := 1
  nz := one_ne_zero
  z := fun _ _ ↦ 0
  w := fun i _ ↦ if i = G.axis then G.R else 0
  τ := id
  dz := fun _ _ ↦ 0
  dw := fun _ _ ↦ 0
  v := fun _ ↦ 1
  zder := fun _ s ↦ hasDerivAt_const s _
  wder := fun _ s ↦ hasDerivAt_const s _
  τder := hasDerivAt_id
  dzc := fun _ ↦ continuous_const
  dwc := fun _ ↦ continuous_const
  vc := continuous_const
  sphere := by intros; simp [ite_pow]
  twist := by simp
  fixed := by simp
  winding := by simp

instance : Nonempty (Lift G) := ⟨pole G⟩

lemma Model.U_nonneg : 0 ≤ G.U := mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma Model.U_le : G.U ≤ 1 := by
  rw [Model.U, ← mul_pow]
  have h := mul_nonneg G.pos.le (G.lo G.top)
  nlinarith [G.small]

namespace Lift
variable {G} (c : Lift G)

def u (s : ℝ) := ∑ j, (G.θ j)^2 * ‖c.z j s‖^2
def h (s : ℝ) := (∑ j, ‖c.dz j s‖^2) + (∑ j, (c.dw j s)^2)
def vert (s : ℝ) := (c.v s)^2 / (1 + c.u s)

def q := ∫ s in (0 : ℝ)..1, c.u s
def H := ∫ s in (0 : ℝ)..1, c.h s
def V := ∫ s in (0 : ℝ)..1, c.vert s
def E := c.H + c.V

@[fun_prop] lemma zc (j : Fin m) : Continuous (c.z j) :=
  continuous_iff_continuousAt.mpr fun s ↦ (c.zder j s).continuousAt

@[fun_prop] lemma wc (j : Fin d) : Continuous (c.w j) :=
  continuous_iff_continuousAt.mpr fun s ↦ (c.wder j s).continuousAt

attribute [fun_prop] dzc dwc vc

@[fun_prop] lemma uc : Continuous c.u := by unfold u; fun_prop
@[fun_prop] lemma hc : Continuous c.h := by unfold h; fun_prop

lemma u_nonneg (s : ℝ) : 0 ≤ c.u s := by unfold u; positivity
lemma h_nonneg (s : ℝ) : 0 ≤ c.h s := by unfold h; positivity
lemma den (s : ℝ) : 0 < 1 + c.u s := by linarith [c.u_nonneg s]
lemma vert_nonneg (s : ℝ) : 0 ≤ c.vert s := div_nonneg (sq_nonneg _) (c.den s).le

@[fun_prop] lemma vertc : Continuous c.vert :=
  (c.vc.pow 2).div (continuous_const.add c.uc) fun s ↦ (c.den s).ne'

lemma q_nonneg : 0 ≤ c.q := integral_nonneg zero_le_one fun s _ ↦ c.u_nonneg s
lemma H_nonneg : 0 ≤ c.H := integral_nonneg zero_le_one fun s _ ↦ c.h_nonneg s
lemma V_nonneg : 0 ≤ c.V := integral_nonneg zero_le_one fun s _ ↦ c.vert_nonneg s
lemma E_nonneg : 0 ≤ c.E := add_nonneg c.H_nonneg c.V_nonneg

lemma weight_bound (x : Fin m → ℂ) :
    (∑ j, (G.θ j)^2 * ‖x j‖^2) ≤ (∑ j, ‖x j‖^2) * (G.θ G.top)^2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.lo j) (G.largest j) _) (sq_nonneg _)

lemma u_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : c.u s ≤ G.U := by
  refine (weight_bound (G := G) (fun j ↦ c.z j s)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← c.sphere s hs]
  exact le_add_of_nonneg_right (by positivity)

lemma q_le : c.q ≤ G.U := by
  have t := integral_mono_on (μ := MeasureTheory.volume) zero_le_one (c.uc.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun _ hs ↦ c.u_le hs)
  simpa [q] using t

/-- Weighted Cauchy–Schwarz by testing the square against a constant. -/
lemma vertical_support (b : ℝ) : 2 * b * c.k - b^2 * (1 + c.q) ≤ c.V := by
  have h : ∀ s, 2 * b * c.v s - b^2 * (1 + c.u s) ≤ c.vert s := by
    intro s
    rw [vert, le_div_iff₀ (c.den s)]
    nlinarith only [sq_nonneg (c.v s - b * (1 + c.u s))]
  have hp : Continuous (fun s ↦ 2 * b * c.v s - b^2 * (1 + c.u s)) := by fun_prop
  have e := integral_mono_on (μ := MeasureTheory.volume) zero_le_one (hp.intervalIntegrable 0 1)
    (c.vertc.intervalIntegrable 0 1) (fun s _ ↦ h s)
  have hw : (∫ s in (0 : ℝ)..1, c.v s) = c.k := by
    rw [integral_eq_sub_of_hasDerivAt (fun s _ ↦ c.τder s) (c.vc.intervalIntegrable _ _),
      c.winding, add_sub_cancel_left]
  rw [integral_sub (f := fun s ↦ 2 * b * c.v s) (g := fun s ↦ b^2 * (1 + c.u s))
      ((continuous_const.mul c.vc).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.add c.uc)).intervalIntegrable _ _),
    integral_const_mul, integral_const_mul, hw, integral_add (f := fun _ ↦ 1) (g := c.u)
      (continuous_const.intervalIntegrable _ _) (c.uc.intervalIntegrable _ _)] at e
  simpa [q, V] using e

lemma vertical : (c.k : ℝ)^2 / (1 + c.q) ≤ c.V := by
  have hn : 0 < 1 + c.q := by linarith [c.q_nonneg]
  refine le_trans (le_of_eq ?_) (c.vertical_support (c.k / (1 + c.q)))
  field_simp
  ring

/-- Twisted modes control the entire quadratic weight. -/
lemma horizontal (hk : c.k = 1 ∨ c.k = -1) : c.q ≤ c.H := by
  have hz : Continuous (fun s ↦ ∑ j, ‖c.dz j s‖ ^ 2) := by fun_prop
  refine le_trans ?_ (integral_mono_on zero_le_one (hz.intervalIntegrable 0 1)
    (c.hc.intervalIntegrable 0 1) (fun s _ ↦ le_add_of_nonneg_right (by positivity)))
  unfold q u
  rw [integral_finsetSum (f := fun j s ↦ (G.θ j)^2 * ‖c.z j s‖^2)
      (fun j _ ↦ (continuous_const.mul ((c.zc j).norm.pow 2)).intervalIntegrable _ _),
    integral_finsetSum (f := fun j s ↦ ‖c.dz j s‖^2)
      (fun j _ ↦ ((c.dzc j).norm.pow 2).intervalIntegrable _ _)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ha : |(c.k : ℝ) * G.θ j| ≤ π := by
    rcases hk with hk | hk <;> simpa [hk, abs_of_nonneg (G.lo j)] using G.hi j
  have h := twisted ha (c.zder j) (c.dzc j) (c.twist j)
  rw [integral_const_mul]
  rcases hk with hk | hk <;> simpa [hk] using h

lemma multi (hk : ¬ (c.k = 1 ∨ c.k = -1)) : 2 ≤ c.V := by
  have hn : 0 < 1 + c.q := by linarith [c.q_nonneg]
  apply le_trans _ c.vertical
  rw [le_div_iff₀ hn]
  have h : 4 ≤ (c.k : ℝ)^2 := by
    have h := c.nz
    rcases (show c.k ≤ -2 ∨ 2 ≤ c.k by omega) with h | h
    · have t : (c.k : ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith
    · have t : (2 : ℝ) ≤ c.k := by exact_mod_cast h
      nlinarith
  linarith [c.q_le, G.U_le]

/-- The entire range of lifts obeys this one hyperbola constraint. -/
lemma barrier : 1 / (1 + c.H) ≤ c.V := by
  have hp : 0 < 1 + c.H := by linarith [c.H_nonneg]
  by_cases hk : c.k = 1 ∨ c.k = -1
  · have t := c.vertical
    have h : (c.k : ℝ)^2 = 1 := by rcases hk with h | h <;> simp [h]
    rw [h] at t
    exact (one_div_le_one_div_of_le (by linarith [c.q_nonneg])
      (add_le_add_right (c.horizontal hk) _)).trans t
  · exact le_trans ((div_le_iff₀ hp).2 (by linarith [c.H_nonneg])) (c.multi hk)

lemma deficit : c.H ^ 2 ≤ (c.E - 1) * (1 + c.H) := by
  have hp : 0 < 1 + c.H := by linarith [c.H_nonneg]
  unfold E
  nlinarith only [(div_le_iff₀ hp).mp c.barrier]

lemma unit : 1 ≤ c.E := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((sq_nonneg _).trans c.deficit) (by linarith [c.H_nonneg]))

end Lift
end Katz
