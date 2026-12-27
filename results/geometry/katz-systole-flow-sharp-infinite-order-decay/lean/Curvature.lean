module

public import Trace
public import Minima

@[expose] public section

/-! The warped-product Ricci expression evaluated on lifted velocities.
The geometric convention behind the two contractions is explained in the note. -/

noncomputable section
open Set Real intervalIntegral
namespace Katz
variable {m d : ℕ} {G : Model m d}

namespace Model
variable (G : Model m d)

def roundRic := ((2*m+d : ℕ) - 2 : ℕ) / (G.R^2 : ℝ)
def K := G.roundRic + (G.θ G.top)^2

lemma K_nonneg : 0 ≤ G.K := by unfold K roundRic; positivity

end Model

namespace Lift
variable (c : Lift G)

def A (s : ℝ) := ∑ j, (G.θ j)^2 * ‖c.dz j s‖^2
def W (s : ℝ) := ∑ j, (G.θ j)^2 *
  ((c.z j s).re * (c.dz j s).re + (c.z j s).im * (c.dz j s).im)

def Hric (s : ℝ) :=
  G.roundRic * c.h s + mixed (c.u s) (c.h s/G.R^2) (c.W s) (c.A s)

def ric (s : ℝ) := c.Hric s + c.Vric s * c.vert s
def totalRic := ∫ s in (0 : ℝ)..1, c.ric s

@[fun_prop] lemma Ac : Continuous c.A := by unfold A; fun_prop
@[fun_prop] lemma Wc : Continuous c.W := by unfold W; fun_prop
@[fun_prop] lemma coordc (i : Axes m d) : Continuous (fun s ↦ c.coord s i) := by
  rcases i with (i|i)|i <;> simp only [coord] <;> fun_prop

lemma Hric_le (s : ℝ) : c.Hric s ≤ G.K * c.h s := by
  have ua := c.u_nonneg s
  have ha : 0 ≤ c.A s := by unfold A; positivity
  have hb : 0 ≤ c.h s := c.h_nonneg s
  rw [Hric, Model.K, add_mul, mixed_formula _ _ _ _ ua]
  apply add_le_add le_rfl
  refine (sub_le_self _ (by positivity)).trans ?_
  refine le_trans (b := c.A s) ?_ ?_
  · rw [div_le_iff₀ (c.den s)]
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_right ha (by linarith))
  · rw [mul_comm]
    refine (weight_bound (G := G) (fun i ↦ c.dz i s)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

@[fun_prop] lemma Hric_cont : Continuous c.Hric := by
  unfold Hric
  simp_rw [fun s ↦ mixed_formula (c.u s) (c.h s/G.R^2) (c.W s) (c.A s) (c.u_nonneg s)]
  fun_prop (disch := intro s; first | exact (c.den s).ne' | exact pow_ne_zero _ (c.den s).ne')

@[fun_prop] lemma Vric_cont : Continuous c.Vric := by
  unfold Vric
  refine continuous_finsetSum _ fun i _ ↦ ?_
  simp_rw [fun s ↦ projected_formula (c.u s) (G.R^2) (c.coord s i) (G.eigen i)
    (c.u_nonneg s) (sq_pos_of_pos G.pos)]
  fun_prop (disch := intro s; first | exact (c.den s).ne' | exact pow_ne_zero _ (c.den s).ne')

@[fun_prop] lemma ric_cont : Continuous c.ric := by unfold ric; fun_prop

/-- Uniform control of the directional variation, before taking an infimum. -/
lemma totalRic_le : c.totalRic ≤ G.K * c.H + G.trace * c.V := by
  have hm : Continuous (fun s ↦ G.K * c.h s + G.trace * c.vert s) := by fun_prop
  have e := integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (c.ric_cont.intervalIntegrable 0 1) (hm.intervalIntegrable 0 1) (fun s hs ↦
      add_le_add (c.Hric_le s) (mul_le_mul_of_nonneg_right (c.Vric_le s hs) (c.vert_nonneg s)))
  rw [integral_add (f := fun s ↦ G.K * c.h s) (g := fun s ↦ G.trace * c.vert s)
    ((continuous_const.mul c.hc).intervalIntegrable _ _)
    ((continuous_const.mul c.vertc).intervalIntegrable _ _),
    integral_const_mul, integral_const_mul] at e
  exact e

theorem pole_totalRic (G : Model m d) : (pole G).totalRic = G.trace := by
  have h : ∀ s, (pole G).ric s = G.trace := by
    intro s
    rw [ric, Vric_pole, Hric, mixed_formula _ _ _ _ ((pole G).u_nonneg s)]
    simp [h, u, W, A, pole, vert]
  unfold totalRic
  simp [h]

end Lift
end Katz
