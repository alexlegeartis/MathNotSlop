import Mathlib.Analysis.Analytic.Linear
import Model
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
open Set
namespace Kirchhoff
noncomputable section
variable {n : ℕ}
def toEuclid : Vec n ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

lemma euclid_dot (lam x y : Vec n) :
    inner ℝ (toEuclid (diag lam x)) (toEuclid y) = dotA lam x y := by
  rw [PiLp.inner_apply]
  unfold dotA
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (lam i*x i) (y i) = _
  rw [Real.inner_apply]

lemma euclid_norm (lam x : Vec n) :
    ‖toEuclid (diag lam x)‖^2 = normA2 lam x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma euclid_energy (lam x : Vec n) (hl : ∀ i, 0 ≤ lam i) :
    ‖toEuclid (diag (fun i => Real.sqrt (lam i)) x)‖^2 = energy lam x := by
  rw [euclid_norm]
  unfold normA2 energy
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,Real.sq_sqrt (hl i)]

lemma euclid_deriv {f : Curve n} {v : Vec n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) :
    HasDerivAt (fun s => toEuclid (f s)) (toEuclid v) t := by
  have hf : HasDerivAt f v t := hasDerivAt_pi.mpr h
  exact (toEuclid (n:=n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

lemma euclid_analytic {f : Curve n} {t : ℝ}
    (h : ∀ i, AnalyticAt ℝ (fun s => f s i) t) :
    AnalyticAt ℝ (fun s => toEuclid (f s)) t := by
  have hf : AnalyticAt ℝ f t := analyticAt_pi_iff.mpr h
  exact ((toEuclid (n:=n)).toContinuousLinearMap.analyticAt (f t)).comp hf

lemma euclid_path {lam a b : Vec n} {c : ℝ → ℝ} {R t : ℝ}
    (p : LinearPath lam c R a b) (ht : t ∈ Ioo (-R) R) :
    AnalyticAt ℝ (fun s => toEuclid (p.f s)) t ∧
    HasDerivAt (fun s => toEuclid (p.f s)) (toEuclid (p.g t)) t ∧
    HasDerivAt (fun s => toEuclid (p.g s)) ((-c t) • toEuclid (diag lam (p.f t))) t := by
  refine ⟨euclid_analytic (p.analytic t ht), euclid_deriv (p.diff t ht), ?_⟩
  rw [← map_smul]
  apply euclid_deriv
  intro i
  rw [Pi.smul_apply, smul_eq_mul]
  unfold diag
  convert p.accel t ht i using 1 <;> first | rfl | ring
end
end Kirchhoff
