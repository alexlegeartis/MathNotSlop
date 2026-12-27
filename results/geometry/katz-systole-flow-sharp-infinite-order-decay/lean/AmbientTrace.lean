module

public import TwistLoops
public import Trace

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

variable {ι : Type} [Fintype ι]

theorem ambient_sum (B : OrthonormalBasis ι ℝ (Ambient m d)) (j : Fin m) :
    ∑ i, ‖(B i).fst j‖^2 = 2 := by
  let e (z : ℂ) : Ambient m d := WithLp.toLp 2 (EuclideanSpace.single j z, 0)
  have he (z : ℂ) (p : Ambient m d) : ⟪e z,p⟫ = ((star z) * p.fst j).re := by
    simp only [e,WithLp.prod_inner_apply,inner_zero_left,add_zero,PiLp.inner_apply]
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro i _ hi; simp [hi]
    · simp
  have re := B.sum_sq_inner_left (e 1)
  have im := B.sum_sq_inner_left (e Complex.I)
  simp only [he,star_one,one_mul,Complex.star_def,Complex.conj_I,neg_mul,
    Complex.neg_re, Complex.I_mul_re,neg_neg] at re im
  simp [e] at re im
  rw [← show (1 : ℝ) + 1 = 2 by norm_num , ← congrArg₂ (· + ·) re im, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring

theorem angular_sum (B : OrthonormalBasis ι ℝ (Ambient m d)) :
    ∑ i, ‖angular G (B i)‖^2 = G.R^2 * G.trace := by
  have h (p : Ambient m d) : ‖angular G p‖^2 =
      ∑ j, (G.R * G.θ j)^2 * ‖p.fst j‖^2 := by
    rw [norm_sq]
    simp [angular,mul_pow,Real.norm_eq_abs]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ambient_sum]
  unfold Model.trace
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

variable [NeZero m]

abbrev N (m d : ℕ) := finrank ℝ (EuclideanSpace ℝ (Fin (dim m d)) × ℝ)
instance dim_nonzero : NeZero (N m d) := ⟨by unfold N; rw [finrank_prod, finrank_self]; omega⟩

theorem adapted (x : S m d) :
    ∃ B : OrthonormalBasis (Fin (N m d)) ℝ (Ambient m d), B 0 = x.val := by
  have h : finrank ℝ (Ambient m d) = Fintype.card (Fin (N m d)) := by
    rw [Fintype.card_fin,N,finrank_prod,finrank_self,finrank_euclideanSpace_fin]
    exact (rank (m := m) (d := d)).out
  let s : Set (Fin (N m d)) := {0}
  let v : Fin (N m d) → Ambient m d := fun _ ↦ x.val
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    change i = 0 at hi
    change j = 0 at hj
    subst i; subst j
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
    simp [s,v]
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq h hv
  exact ⟨B,hB 0 rfl⟩
end Katz.Twist
