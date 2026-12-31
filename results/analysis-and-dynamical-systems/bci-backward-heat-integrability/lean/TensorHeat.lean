import PiSmooth
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Coordinate model of real dimension d+1, with product Lebesgue volume. -/
def heatD (d : ℕ) (t : ℝ) (f : ℝ×(Fin d→ℝ) → ℝ) (x : ℝ×(Fin d→ℝ)) : ℝ :=
  ∫ y, kernel t x.1 y.1 * (∏ i, kernel t (x.2 i) (y.2 i))*f y
def eG (t x : ℝ) : ℝ := (Real.sqrt (q 1 t))⁻¹ * Real.exp (-x^2/q 1 t)
def phi (d : ℕ) (t : ℝ) (x : Fin d→ℝ) : ℝ := ∏ i, eG t (x i)
theorem kernelD_identity (d : ℕ) (t : ℝ) (x y : ℝ×(Fin d→ℝ)) :
    kernel t x.1 y.1 * (∏ i, kernel t (x.2 i) (y.2 i)) =
    ((Real.sqrt (4*Real.pi*t))⁻¹)^(d+1) *
      Real.exp (-((x.1-y.1)^2+∑ i, (x.2 i-y.2 i)^2)/(4*t)) := by
  unfold kernel
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have heq : ∑ i : Fin d, -(x.2 i-y.2 i)^2/(4*t) =
      -(∑ i : Fin d,(x.2 i-y.2 i)^2)/(4*t) := by
    simp only [neg_div,Finset.sum_neg_distrib,Finset.sum_div]
  rw [heq, pow_succ ((Real.sqrt (4*Real.pi*t))⁻¹) d]
  rw [show -((x.1-y.1)^2+∑ i : Fin d,(x.2 i-y.2 i)^2)/(4*t) =
      -(x.1-y.1)^2/(4*t)+(-(∑ i : Fin d,(x.2 i-y.2 i)^2)/(4*t)) by ring, Real.exp_add]
  ring
theorem heatD_normalized (d : ℕ) {t : ℝ} (ht : 0 < t) (f : ℝ×(Fin d→ℝ) → ℝ)
    (x : ℝ×(Fin d→ℝ)) :
    heatD d t f x =
      ∫ y : ℝ×(Fin d→ℝ), ((Real.sqrt (4*Real.pi*t))⁻¹)^(d+1) *
        Real.exp (-((x.1-y.1)^2+∑ i,(x.2 i-y.2 i)^2)/(4*t))*f y := by
  unfold heatD
  congr 1
  funext y
  rw [kernelD_identity]
theorem heat_Gaus (gauss : GaussianCosIntegral) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heat t Gaus x = eG t x := by
  have heq : Gaus = packet 1 1 0 0 := by funext x; simp [Gaus,packet]
  rw [heq,heat_packet gauss (by norm_num) ht]
  simp [evolved,eG,one_div,neg_div]
theorem eG_pos {t : ℝ} (ht : 0 < t) (x : ℝ) : 0 < eG t x := by
  unfold eG
  positivity [q_pos (r:=(1:ℝ)) ht.le]
theorem eG_continuous (t : ℝ) : Continuous (eG t) := by unfold eG; fun_prop
theorem phi_continuous (d : ℕ) (t : ℝ) : Continuous (phi d t) := by
  unfold phi
  exact continuous_finsetProd _ fun i _ => (eG_continuous t).comp (continuous_apply i)
theorem phi_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Fin d→ℝ) : 0 < phi d t x :=
  Finset.prod_pos fun i _ => eG_pos ht (x i)
theorem heatD_tensor (gauss : GaussianCosIntegral) (d : ℕ) {t : ℝ} (ht : 0 < t)
    (f : ℝ→ℝ) (x : ℝ×(Fin d→ℝ)) :
    heatD d t (extend d f) x = heat t f x.1 * phi d t x.2 := by
  unfold heatD
  have heq : (fun y : ℝ×(Fin d→ℝ) =>
      kernel t x.1 y.1 * (∏ i, kernel t (x.2 i) (y.2 i))*extend d f y) =
      fun y => (kernel t x.1 y.1*f y.1)*(∏ i : Fin d, kernel t (x.2 i) (y.2 i)*Gaus (y.2 i)) := by
    funext y
    unfold extend gaussPi
    rw [Finset.prod_mul_distrib]
    ring
  rw [heq]
  change (∫ y : ℝ×(Fin d→ℝ), (kernel t x.1 y.1*f y.1)*
      (∏ i : Fin d, kernel t (x.2 i) (y.2 i)*Gaus (y.2 i))
      ∂((volume : Measure ℝ).prod (volume : Measure (Fin d→ℝ)))) = _
  rw [integral_prod_mul (fun y : ℝ => kernel t x.1 y*f y)
    (fun y : Fin d→ℝ => ∏ i : Fin d, kernel t (x.2 i) (y i)*Gaus (y i)),
    integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (y : ℝ) => kernel t (x.2 i) y*Gaus y)]
  change heat t f x.1 * (∏ i : Fin d, heat t Gaus (x.2 i)) = _
  simp only [heat_Gaus gauss ht,phi]
end
end BCI
