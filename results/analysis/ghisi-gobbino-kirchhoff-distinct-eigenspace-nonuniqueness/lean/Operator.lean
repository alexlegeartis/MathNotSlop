import Euclid
import Mathlib.Analysis.InnerProductSpace.Adjoint
namespace Kirchhoff
noncomputable section
variable {n : ℕ}
def vecDiag (lam : Vec n) : Vec n →L[ℝ] Vec n where
  toFun := diag lam
  map_add' x y := by funext i; simp [diag,mul_add]
  map_smul' c x := by funext i; simp [diag,mul_left_comm]
  cont := by unfold diag; fun_prop

def euclidDiag (lam : Vec n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  toEuclid.toContinuousLinearMap.comp ((vecDiag lam).comp toEuclid.symm.toContinuousLinearMap)

lemma ed_apply (lam x : Vec n) : euclidDiag lam (toEuclid x) = toEuclid (diag lam x) := by
  change toEuclid (vecDiag lam (toEuclid.symm (toEuclid x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma ed_self (lam : Vec n) : IsSelfAdjoint (euclidDiag lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change inner ℝ (euclidDiag lam x) y = inner ℝ x (euclidDiag lam y)
  obtain ⟨u,rfl⟩ := toEuclid.surjective x
  obtain ⟨v,rfl⟩ := toEuclid.surjective y
  rw [ed_apply, ed_apply, euclid_dot, real_inner_comm (toEuclid (diag lam v)) (toEuclid u), euclid_dot]
  unfold dotA
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma ed_nonneg (lam : Vec n) (hl : ∀ i, 0 ≤ lam i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ inner ℝ (euclidDiag lam x) x := by
  obtain ⟨u,rfl⟩ := toEuclid.surjective x
  rw [ed_apply,euclid_dot]
  exact Finset.sum_nonneg fun i _ => by
    rw [mul_assoc]
    exact mul_nonneg (hl i) (mul_self_nonneg _)

lemma ed_eig (lam x : Vec n) (e : ℝ) :
    eig lam x e ↔ toEuclid x ≠ 0 ∧ euclidDiag lam (toEuclid x) = e • toEuclid x := by
  unfold eig
  rw [ed_apply]
  constructor
  · rintro ⟨h,E⟩
    refine ⟨?_,?_⟩
    · intro Z
      apply h
      apply (toEuclid (n:=n)).injective
      simpa using Z
    · rw [E,map_smul]
  · rintro ⟨h,E⟩
    refine ⟨?_,?_⟩
    · intro Z
      apply h
      rw [Z,map_zero]
    · apply (toEuclid (n:=n)).injective
      rw [map_smul]
      exact E

lemma weighted_analytic (weights : Vec n) {f : Curve n} {t : ℝ}
    (h : ∀ i, AnalyticAt ℝ (fun s => f s i) t) :
    AnalyticAt ℝ (fun s => euclidDiag weights (toEuclid (f s))) t :=
  ((euclidDiag weights).analyticAt _).comp (euclid_analytic h)
end
end Kirchhoff
