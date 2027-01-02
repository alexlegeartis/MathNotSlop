import Polynomial
open Set Metric MeasureTheory Real
noncomputable section
namespace NP
/-- Poisson-kernel density of the Green function
   (‖x‖⁻¹ - w(x))/(4π). The norm has the outward sign by positivity
   inside and the Hopf boundary lemma. -/
def density (w : V → ℝ) (x : V) : ℝ :=
  ‖(‖x‖⁻¹ ^ 3) • x + grad w x‖ / (4 * Real.pi)

/-- Classical Dirichlet Green-function representation (Evans §2.2.4,
   Theorem 12), the maximum principle and Hopf lemma. It is stated for
   every smooth positively curved body, every harmonic corrector and
   every exterior point, not just for the witness below. -/
def GreenRepresentation : Prop :=
  ∀ (K : Set V) (w : V → ℝ), GoodBody K → (0 : V) ∈ interior K →
    ContDiff ℝ (⊤ : ℕ∞) w → (∀ x, Lap w x = 0) →
    (∀ x ∈ frontier K, w x = ‖x‖⁻¹) →
    (∀ x ∈ frontier K, ContDiffAt ℝ (⊤ : ℕ∞) (density w) x ∧ 0 < density w x) ∧
    ∀ y ∉ K, potential K (density w) y = ‖y‖⁻¹

theorem corrector_on_level {t : ℝ} (ht : 0 < t) (ht' : t < 1/100)
    {x : V} (hx : ‖x‖ < 2) (he : energy t x = 1) : u t x = ‖x‖⁻¹ := by
  have hu := u_pos ht ht' hx.le
  have hprod : (‖x‖ * u t x)^2 = 1 := by
    unfold energy qnorm at he
    rw [mul_pow,he]
  have hnn : 0 ≤ ‖x‖ * u t x := mul_nonneg (norm_nonneg _) (by linarith)
  have heq : ‖x‖ * u t x = 1 := by nlinarith
  have hne : ‖x‖ ≠ 0 := by intro h; rw [h,zero_mul] at heq; norm_num at heq
  rw [inv_eq_one_div, eq_div_iff hne]
  linarith [mul_comm ‖x‖ (u t x)]

theorem density_poles {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) :
    density (u t) north = (1+2*t)/(4*Real.pi) ∧
    density (u t) south = (1-2*t)/(4*Real.pi) := by
  have hn := grad_poles north (H_smooth.differentiable (by simp) north) (Or.inl rfl)
  have hs := grad_poles south (H_smooth.differentiable (by simp) south) (Or.inr rfl)
  have en : north + t • xyz 0 0 2 = (1+2*t) • north := by
    apply ext3 <;> simp [north] <;> ring
  have es : south + t • xyz 0 0 2 = (1-2*t) • south := by
    apply ext3 <;> simp [south] <;> ring
  constructor
  · rw [density,norm_north,inv_one,one_pow,one_smul,grad_u,hn,en,norm_smul,norm_north,
        mul_one,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1+2*t)]
  · rw [density,norm_south,inv_one,one_pow,one_smul,grad_u,hs,es,norm_smul,norm_south,
        mul_one,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-2*t)]
end NP
