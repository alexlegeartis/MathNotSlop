module

public import Mixed

@[expose] public section

/-! Trace in the projected ambient frame. Projecting the Cartesian basis onto
the tangent hyperplane gives a Parseval frame, so no local choice of basis is needed. -/
noncomputable section
open Set Real
namespace Katz
variable {m d : ℕ}

abbrev Axes (m d : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin d

namespace Model
variable (G : Model m d)

def eigen : Axes m d → ℝ
  | .inl (.inl j) => (G.θ j)^2
  | .inl (.inr j) => (G.θ j)^2
  | .inr _ => 0

def trace := 2 * ∑ j, G.θ j ^ 2

lemma trace_nonneg : 0 ≤ G.trace := by unfold trace; positivity

lemma eigen_sum : ∑ i, G.eigen i = G.trace := by
  simp [Fintype.sum_sum_type, trace, eigen, two_mul]

end Model

/-- Inputs b,W,A to the mixed-curvature calculation for the projection of an
ambient coordinate vector. Here r=R², x=pᵢ, l=Bᵢᵢ. -/
def projected (u r x l : ℝ) :=
  mixed u ((1 - x^2/r)/r) ((l - u/r)*x)
    (l - 2*l*x^2/r + u*x^2/r^2)

lemma projected_formula (u r x l : ℝ) (hu : 0 ≤ u) (hr : 0 < r) :
    projected u r x l =
      (l - u/r - 2/r * (l*x^2 - u/r*x^2))/(1+u) -
        3 * ((l - u/r)*x)^2 / (1+u)^2 := by
  rw [projected, mixed_formula _ _ _ _ hu]
  congr 2
  field_simp
  ring

/-- Vertical trace for arbitrary principal directions of B. -/
lemma trace_formula {ι : Type*} [Fintype ι] {u r : ℝ} (p l : ι → ℝ)
    (hu : 0 ≤ u) (hr : 0 < r) (hs : ∑ i, p i ^ 2 = r) (hb : ∑ i, l i * p i ^ 2 = u) :
    (∑ i, projected u r (p i) (l i)) =
      ((∑ i, l i) - Fintype.card ι * (u/r))/(1+u) -
        3 * (∑ i, ((l i - u/r)*p i)^2) / (1+u)^2 := by
  simp_rw [fun x a ↦ projected_formula u r x a hu hr]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hb, hs, div_mul_cancel₀ _ hr.ne', sub_self, mul_zero, sub_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

namespace Lift
variable {G : Model m d} (c : Lift G)

def coord (s : ℝ) : Axes m d → ℝ
  | .inl (.inl j) => (c.z j s).re
  | .inl (.inr j) => (c.z j s).im
  | .inr j => c.w j s

lemma coord_sum (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∑ i, c.coord s i ^ 2 = G.R ^ 2 := by
  simpa [Fintype.sum_sum_type, coord, Complex.sq_norm, Complex.normSq_apply,
    Finset.sum_add_distrib, ← sq] using c.sphere s hs

lemma weight_sum (s : ℝ) : ∑ i, G.eigen i * c.coord s i ^ 2 = c.u s := by
  simp [Fintype.sum_sum_type, coord, Model.eigen, u, Complex.sq_norm,
    Complex.normSq_apply, mul_add, Finset.sum_add_distrib, ← sq]

def Vric (s : ℝ) := ∑ i, projected (c.u s) (G.R^2) (c.coord s i) (G.eigen i)

theorem Vric_formula (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    c.Vric s =
      (G.trace - Fintype.card (Axes m d) * (c.u s/G.R^2))/(1+c.u s) -
        3 * (∑ i, ((G.eigen i - c.u s/G.R^2)*c.coord s i)^2) / (1+c.u s)^2 := by
  rw [Vric, trace_formula _ _ (c.u_nonneg s) (sq_pos_of_pos G.pos)
    (c.coord_sum s hs) (c.weight_sum s), G.eigen_sum]

theorem Vric_le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : c.Vric s ≤ G.trace := by
  have hu := c.u_nonneg s
  rw [c.Vric_formula s hs]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [div_le_iff₀ (c.den s)]
  refine (sub_le_self _ (by positivity)).trans ?_
  exact le_mul_of_one_le_right G.trace_nonneg (by linarith)

lemma Vric_pole (G : Model m d) (s : ℝ) : (pole G).Vric s = G.trace := by
  have hu : (pole G).u s = 0 := by simp [u, pole]
  unfold Vric
  rw [hu, ← G.eigen_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [projected_formula _ _ _ _ le_rfl (sq_pos_of_pos G.pos)]
  rcases i with (i|i)|i <;> simp [coord, Model.eigen, pole]

end Lift
end Katz
